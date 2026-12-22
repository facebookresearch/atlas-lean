/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Whole-prefix agreement of locally coupled walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition rows, pp. 35–36; §6.1.1, Definition 6.2, p. 169. Vadhan
defines finite walks and statistical difference. The optimization here is among stepwise row
couplings, not unrestricted couplings of completed paths.
-/

@[expose] public section
namespace MathlibExt.Probability.CoadaptedWalkPrefixOverlap
open Finset
variable {I : Type*} [Fintype I]

/-- **Local coupling at an agreeing state.** The three-index table gives nonnegative joint
transition mass with the two supplied rows as marginals. Once a disagreement has happened
the event of complete prefix agreement is lost, so no off-diagonal starting-state data is
needed for this particular objective.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition rows, pp. 35–36; §6.1.1, Definition 6.2, p. 169. Vadhan
gives one-step walk probabilities. Joint transitions comparing the two walks are local to this
result. -/
def Fits (P Q : I → I → ℝ) (C : I → I → I → ℝ) := (∀ i j k, 0 ≤ C i j k) ∧
  (∀ i j, ∑ k, C i j k = P i j) ∧ ∀ i k, ∑ j, C i j k = Q i k

/-- **Whole-prefix agreement probability.** Propagate a unit terminal reward back through
a chronological list of diagonal transition tables. A diagonal transition only contributes
when both walks take the same next state; a later reunion cannot undo a disagreement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition rows, pp. 35–36; §6.1.1, Definition 6.2, p. 169. The book
iterates ordinary walk matrices. Here the diagonal table may lose mass at every step. -/
noncomputable def survive : List (I → I → ℝ) → I → ℝ
  | [],_ => 1
  | A::L,i => ∑ j,A i j*survive L j

private theorem rowCouple (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (unit : ∑ i, p i = ∑ i, q i) :
    ∃ c : I → I → ℝ, (∀ i j, 0 ≤ c i j) ∧ (∀ i, ∑ j,c i j=p i) ∧
      (∀ j, ∑ i,c i j=q j) ∧ ∀ i,c i i=min (p i) (q i) := by
  classical
  let d := fun i ↦ min (p i) (q i); let a := fun i ↦ p i-d i; let b := fun i ↦ q i-d i
  let t := ∑ i,a i
  have an i : 0 ≤ a i := sub_nonneg.mpr (min_le_left ..)
  have bn i : 0 ≤ b i := sub_nonneg.mpr (min_le_right ..)
  have ab : (∑ i,b i)=t := by simp only [t,a,b,sum_sub_distrib,unit]
  have zero i : a i*b i=0 := by dsimp [a,b,d]; rcases le_total (p i) (q i) with h|h <;> simp [h]
  let c := fun i j ↦ (if i=j then d i else 0)+a i*b j/t
  have tn : 0 ≤ t := sum_nonneg fun i _ ↦ an i
  have remA i : a i*t/t=a i := by
    by_cases e : t=0
    · have z := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ an j)).mp e i (mem_univ _); simp [e,z]
    · field_simp
  have remB j : t*b j/t=b j := by
    by_cases e : t=0
    · have z := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ bn i)).mp (ab.trans e) j (mem_univ _)
      simp [e,z]
    · field_simp
  refine ⟨c,?_,?_,?_,?_⟩
  · intro i j; apply add_nonneg _ (div_nonneg (mul_nonneg (an i) (bn j)) tn)
    split_ifs; · exact le_min (hp i) (hq i)
    · rfl
  · intro i; dsimp only [c]; rw [sum_add_distrib,← sum_div,← mul_sum,ab,remA]; simp [a]
  · intro j; dsimp only [c]; rw [sum_add_distrib,← sum_div,← sum_mul]; change _ + t*b j/t = _
    rw [remB]; simp [b]
  · intro i; simp [c,zero,d]

/-- **One coupling maximizes every agreement horizon.** For two finite nonnegative
stochastic row tables there is a local coupling whose diagonal is the entrywise minimum
of the two kernels. This single choice attains at every horizon the upper bound obtained
by iterating the minimum kernel. Even a time-dependent list of local couplings cannot exceed
it. The assertion is about stepwise couplings; it does not optimize arbitrary offline
couplings of complete trajectories.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition rows, pp. 35–36; §6.1.1, Definition 6.2, p. 169. The
source describes finite walks and statistical distance. For each state `i`, the table `C i`
with diagonal `min (P i j) (Q i j)` is the optimal coupling of the rows `P i ·` and `Q i ·`
constructed in D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed.,
Proposition 4.7, Remark 4.8 and its proof, pp. 50–52. The bound over lists of local couplings
is derived here. -/
theorem optimal (P Q : I → I → ℝ) (p : ∀ i j, 0 ≤ P i j) (q : ∀ i j, 0 ≤ Q i j)
    (unitP : ∀ i, ∑ j, P i j = 1) (unitQ : ∀ i, ∑ j, Q i j = 1) :
    ∃ C, Fits P Q C ∧ (∀ i j,C i j j=min (P i j) (Q i j)) ∧
      ∀ L : List (I → I → I → ℝ), (∀ A ∈ L,Fits P Q A) → ∀ i,
        survive (L.map fun A i j ↦ A i j j) i ≤
          survive (List.replicate L.length (fun i j ↦ C i j j)) i := by
  classical
  choose C h using fun i ↦ rowCouple (P i) (Q i) (p i) (q i) ((unitP i).trans (unitQ i).symm)
  have fit : Fits P Q C := ⟨fun i ↦ (h i).1,fun i ↦ (h i).2.1,fun i ↦ (h i).2.2.1⟩
  refine ⟨C,fit,fun i ↦ (h i).2.2.2,?_⟩
  have pos (L : List (I → I → I → ℝ)) (ok : ∀ A ∈ L,Fits P Q A) (i : I) :
      0 ≤ survive (L.map fun A i j ↦ A i j j) i := by
    induction L generalizing i with
    | nil => simp [survive]
    | cons A L ih => exact sum_nonneg fun j _ ↦ mul_nonneg ((ok A (by simp)).1 i j j)
                        (ih (fun B hb ↦ ok B (by simp [hb])) j)
  intro L; induction L with
  | nil => simp [survive]
  | cons A L ih =>
    intro ok i; have ha := ok A (by simp)
    have tail : ∀ B ∈ L,Fits P Q B := fun B hb ↦ ok B (by simp [hb])
    simp only [List.map_cons,List.length_cons,List.replicate_succ,survive]
    apply sum_le_sum; intro j _; apply mul_le_mul _ (ih tail j) (pos L tail j) (fit.1 i j j)
    rw [(h i).2.2.2]; apply le_min
    · rw [← ha.2.1 i j]; exact single_le_sum (fun k _ ↦ ha.1 i j k) (mem_univ j)
    · rw [← ha.2.2 i j]; exact single_le_sum (fun k _ ↦ ha.1 i k j) (mem_univ j)

end MathlibExt.Probability.CoadaptedWalkPrefixOverlap
