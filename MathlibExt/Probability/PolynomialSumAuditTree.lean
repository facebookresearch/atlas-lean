/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.SumCheck
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Adaptive polynomial sum checks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3 and Lemma 2.4, pp. 13–14. Vadhan gives a randomized polynomial identity test
and its root bound. The interactive sum-claim recursion and product soundness bound for nonuniform
rounds are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PolynomialSumAuditTree
open Polynomial Finset
variable {F : Type*} [Field F] [DecidableEq F]

/-- **Total number of challenge paths.** For each round specify a finite challenge set in
the field and a natural degree limit. With independent uniform challenges on nonempty sets,
all full paths are equally likely. The count also handles an empty round set algebraically.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3 and Lemma 2.4, pp. 13–14. Vadhan samples evaluation points from a finite set.
Here each stage may have its own set. -/
def total : List (Finset F × ℕ) → ℕ
  | [] => 1
  | (S,_)::L => S.card * total L

/-- **Guaranteed count of rejected paths.** Starting from an incorrect sum claim, multiply
the number of challenges in excess of each round's degree limit. Natural subtraction makes
an uninformative stage contribute zero rather than a negative count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3 and Lemma 2.4, pp. 13–14. Lemma 2.4 bounds roots for one polynomial identity.
The product counts persistent false claims over several rounds here. -/
def safe : List (Finset F × ℕ) → ℕ
  | [] => 1
  | (S,d)::L => (S.card-d) * safe L

/-- **Adaptive rejection count.** Messages are polynomials over a finite field indexed by
the previous challenges in reverse order. At each round reject all remaining paths on a degree
or endpoint-sum failure; otherwise ask for the selected evaluation as the next claim. At a
leaf compare the claim with an independently available correct terminal value.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3 and Lemma 2.4, pp. 13–14. The source describes polynomial identity testing.
The transcript-dependent sum verifier is defined here. -/
def reject (truth : List F → F) (send : List F → F[X]) :
    List (Finset F × ℕ) → List F → F → ℕ
  | [],h,c => if c=truth h then 0 else 1
  | (S,d)::L,h,c => if (send h).natDegree ≤ d ∧ (send h).eval 0 + (send h).eval 1 = c then
      ∑ r ∈ S, reject truth send L (r::h) ((send h).eval r) else S.card*total L

/-- **Consistent truth tree.** At each nonterminal history an honest polynomial over the
field obeys the degree bound, its Boolean endpoint sum is the current claim, and evaluating
it at an allowed challenge gives the corresponding child claim. Impose this only on reachable
challenge histories down to the stated horizon.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3 and Lemma 2.4, pp. 13–14. This local consistency invariant links successive
root checks; it is not part of Vadhan's single identity test. -/
def Consistent (truth : List F → F) (honest : List F → F[X]) : List (Finset F × ℕ) → List F → Prop
  | [],_ => True
  | (S,d)::K,l => (honest l).natDegree ≤ d ∧ (honest l).eval 0 + (honest l).eval 1 = truth l ∧
    ∀ r ∈ S, (honest l).eval r = truth (r::l) ∧ Consistent truth honest K (r::l)

/-- **Completeness and product soundness for adaptive transcripts.** On a finite field, an
honest polynomial at every internal history must satisfy the current degree bound, sum to
the true claim at zero and one, and give the true next claim at every allowed challenge.
Under those hypotheses the honest prover never fails from a true claim. From a false claim,
every history-dependent prover is rejected on at least the product of the per-stage excess
counts. For nonempty uniform challenge sets divide by their product of sizes to obtain a
rejection probability. No independent choices by the prover are assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.3 and Lemma 2.4, pp. 13–14. The book gives a one-stage root estimate. The
current proof uses the library's one-stage agreement bound to propagate false claims recursively.
-/
theorem verify [Finite F] (truth : List F → F) (honest send : List F → F[X])
    (L : List (Finset F × ℕ)) (h : List F) (c : F) :
    Consistent truth honest L h → reject truth honest L h (truth h) = 0 ∧
      (c ≠ truth h → safe L ≤ reject truth send L h c) := by
  let _ := Fintype.ofFinite F
  have le (K : List (Finset F × ℕ)) : safe K ≤ total K := by
    induction K with
    | nil => rfl
    | cons a K ih => exact Nat.mul_le_mul (Nat.sub_le ..) ih
  induction L generalizing h c with
  | nil => intro _; refine ⟨by simp [reject],fun ne ↦ ?_⟩; simp [reject,safe,ne]
  | cons a L ih =>
    obtain ⟨S,d⟩ := a; rintro ⟨deg,ep,ok⟩; refine ⟨?_,?_⟩
    · simp only [reject,deg,ep,and_self,ite_true]; apply sum_eq_zero; intro r hr
      rw [(ok r hr).1]; exact (ih (r::h) (truth (r::h)) (ok r hr).2).1
    · intro bad; by_cases msg : (send h).natDegree ≤ d ∧ (send h).eval 0 + (send h).eval 1 = c
      · have ne : send h ≠ honest h := fun eq ↦ bad (by rw [← msg.2,eq,ep])
        have bound := MathlibExt.Complexity.SumCheck.card_agree_le _ _ d deg msg.1 ne
        let A := S.filter (fun r ↦ (send h).eval r = (honest h).eval r)
        have cnt : A.card ≤ d := (card_le_card (filter_subset_filter _ (subset_univ S))).trans bound
        have small : S.card-d ≤ (S \ A).card := by
          rw [card_sdiff_of_subset (show A ⊆ S from filter_subset ..)]
          exact Nat.sub_le_sub_left cnt _
        calc safe ((S,d)::L) ≤ (S \ A).card * safe L := Nat.mul_le_mul_right _ small
             _ = ∑ _ ∈ S \ A, safe L := by simp
             _ ≤ ∑ r ∈ S \ A, reject truth send L (r::h) ((send h).eval r) := by
               apply sum_le_sum; intro r hr; obtain ⟨sr,nr⟩ := mem_sdiff.mp hr
               apply (ih (r::h) _ (ok r sr).2).2; rw [← (ok r sr).1]
               exact fun e ↦ nr (mem_filter.mpr ⟨sr,e⟩)
             _ ≤ reject truth send ((S,d)::L) h c := by
               simp only [reject,msg]
               exact sum_le_sum_of_subset_of_nonneg sdiff_subset (by simp)
      · simpa only [reject,msg,ite_false,total] using le ((S,d)::L)

end MathlibExt.Probability.PolynomialSumAuditTree
