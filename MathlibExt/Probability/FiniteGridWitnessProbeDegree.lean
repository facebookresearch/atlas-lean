/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Finite-grid reciprocal witness estimation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, DNF occurrences and multiplicities, pp. 29–30. Vadhan uses assignment-witness pairs for
approximate counting. The exact degree and probe threshold for a signed reciprocal charge on a
supplied grid are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FiniteGridWitnessProbeDegree
open Finset Polynomial

/-- **Expected score polynomial of a bounded binary witness experiment.** A leaf pays
a real constant and consumes no trial. A branch draws one independent witness check
with success probability $x$ and then uses the selected remaining experiment. This
inductive predicate also permits earlier stopping by padding with identical branches.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, DNF occurrences and multiplicities, pp. 29–30. Vadhan samples assignment-witness
occurrences. The signed bounded-depth response model used to estimate the reciprocal charge is
defined here. -/
inductive attainable : ℕ → ℝ[X] → Prop
  | leaf (c : ℝ) : attainable 0 (C c)
  | step {n : ℕ} {p q : ℝ[X]} : attainable n p → attainable n q →
      attainable (n+1) ((1-X)*p+X*q)

private theorem affine {n : ℕ} {p : ℝ[X]} (h : attainable n p) (a b : ℝ) :
    attainable n (C a*p+C b) := by
  induction h with
  | leaf c => simpa only [← C_mul,← C_add] using attainable.leaf (a*c+b)
  | step hp hq ih jh => convert attainable.step ih jh using 1; ring

/-- **Exactly one fewer probe than possible positive rates suffices for an unbiased reciprocal.**
A nonempty finite set of nonzero real witness rates is supplied, with values in $(0,1]$
for the probabilistic interpretation. Among signed binary experiments unbiased for the
reciprocal rate at every grid point, the least possible uniform bound on their depth
is the grid size minus one. Arbitrarily signed real leaf weights are allowed; the result
does not assert bounded variance or a nonnegative response on every transcript.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, DNF occurrences and multiplicities, pp. 29–30. Vadhan uses occurrence sampling to
approximate a union size. The grid-specific sharp witness-check depth for an unbiased
inverse-multiplicity score is proved here. -/
theorem sharp (S : Finset ℝ) (ne : S.Nonempty) (pos : ∀ x ∈ S, x ≠ 0) :
    IsLeast {k : ℕ | ∃ p : ℝ[X],attainable k p ∧ ∀ x∈S,x*p.eval x=1} (S.card-1) := by
  classical
  have construct (T : Finset ℝ) (nz : ∀ x∈T,x≠0) (live : T.Nonempty) :
      ∃ p : ℝ[X],attainable (T.card-1) p ∧ ∀ x∈T,x*p.eval x=1 := by
    induction T using Finset.induction_on with
    | empty => exact (not_nonempty_empty live).elim
    | @insert a T ha ih =>
      have an := nz a (mem_insert_self ..); by_cases e : T=∅
      · subst T; refine ⟨C a⁻¹,by simpa using attainable.leaf a⁻¹,?_⟩
        intro x hx; simp only [insert_empty_eq,mem_singleton] at hx; subst x; simp [an]
      · obtain ⟨p,ok,fit⟩ := ih
          (fun x hx ↦ nz x (mem_insert_of_mem hx)) (nonempty_iff_ne_empty.mpr e)
        let l := C (1:ℝ)*p+C a⁻¹; let r := C (1-a⁻¹)*p+C a⁻¹
        have cap : (insert a T).card-1=T.card-1+1 := by
          rw [card_insert_of_notMem ha]; have := card_pos.mpr (nonempty_iff_ne_empty.mpr e); omega
        refine ⟨(1-X)*l+X*r,cap ▸ attainable.step (affine ok 1 _) (affine ok _ _),?_⟩
        intro x hx; simp only [eval_add,eval_sub,eval_mul,eval_X,eval_one,l,r,eval_C]
        rcases mem_insert.mp hx with rfl|old
        · field_simp [an]; ring
        · have h := fit x old; field_simp [an]; linear_combination (a-x)*h
  refine ⟨construct S pos ne,?_⟩; rintro k ⟨p,ok,fit⟩
  have bound {j P} (h : attainable j P) : P.natDegree≤j := by
    induction h with
    | leaf => simp
    | @step n a b ha hb ia ib =>
      apply (natDegree_add_le ..).trans; apply max_le
      · apply natDegree_mul_le.trans; have v := natDegree_sub_le (1:ℝ[X]) X; simp at v; omega
      · apply natDegree_mul_le.trans; simp; omega
  by_contra! lt; have d : (X*p-1).natDegree<S.card := by
    have a := (natDegree_sub_le (X*p) 1).trans (max_le_max_right _ natDegree_mul_le)
    have b := bound ok; simp at a; omega
  have zero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (X*p-1) (f := fun i : S ↦ (i:ℝ))
    Subtype.val_injective (fun i ↦ by simp [fit i i.property]) (by simpa using d)
  have h := congrArg (Polynomial.eval 0) zero; simp at h

end MathlibExt.Probability.FiniteGridWitnessProbeDegree
