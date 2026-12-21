/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A distinct-count test for reused flat supports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9 and flat sources, pp. 173–174; §7.3.1, multiple samples, pp. 225–227.
Vadhan defines flat sources and analyzes products of independent sample laws. Here the hidden
support itself is held fixed across draws, which can change the unconditional transcript law even
though each coordinate is uniform.
-/

@[expose] public section
namespace MathlibExt.Probability.ReusedFlatSupportTest
open Finset
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Transcript mass from one hidden support.** Model the hidden uniform support by
uniformly choosing the excluded symbols. Given this exclusion, successive draws are iid
on the remaining $K$ symbols. The support is not drawn afresh at each observation. Read
the formula as a probability only for a positive feasible support size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9 and flat sources, pp. 173–174; §7.3.1, multiple samples, pp. 225–227.
Vadhan describes flat sources and independent products. This hidden-mixture experiment is a
product conditionally on the support but generally not after it is forgotten. -/
noncomputable def shared (K : ℕ) {t : ℕ} (x : Fin t → X) :=
  let N := Fintype.card X
  let excluded := (univ : Finset X).powersetCard (N-K)
  (∑ A ∈ excluded,if Disjoint A (univ.image x) then (1/(K:ℝ))^t else 0)/(excluded.card:ℝ)

/-- **Optimal transcript test needs only the distinct count.** For a finite alphabet
and a positive feasible support size, compare the shared-support experiment with iid draws
from the entire alphabet. A word seeing $d$ symbols is compatible with exactly the number
of ways to exclude $N-K$ symbols among the $N-d$ unseen ones. Its mass is nonincreasing
in $d$ and vanishes for $d>K$. The most favorable event for the shared law keeps exactly
the positive-excess distinct-count classes, achieving the sum of their excess masses.
Strictly negative classes cannot improve this event; ties may be included or omitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9 and flat sources, pp. 173–174; §7.3.1, multiple samples, pp. 225–227. The
text analyzes indistinguishability for independent samples. This finite optimum over unrestricted
events is for a hidden support reused across samples, not a computational reduction. -/
theorem distinguish (K t : ℕ) (pos : 0 < K) (fit : K ≤ Fintype.card X) :
    let N := Fintype.card X; let d := fun x : Fin t → X ↦ (univ.image x).card
    let score := fun r : ℕ ↦ (((N-r).choose (N-K):ℝ)*(1/(K:ℝ))^t)/((N.choose (N-K)):ℝ)
    let fresh := (1/(N:ℝ))^t; let gain := fun A : Finset (Fin t → X) ↦ ∑ x ∈ A,(shared K x-fresh)
    let test := univ.filter (fun x ↦ fresh < score (d x))
    (∀ x,shared K x=score (d x)) ∧ Antitone score ∧ (∀ x,K<d x → shared K x=0) ∧
      (∀ A,gain A ≤ gain test) ∧ gain test=∑ x : Fin t → X,max (score (d x)-fresh) 0 := by
  classical
  intro N d score fresh gain test
  have norm : 0 < (N.choose (N-K):ℝ) := by exact_mod_cast Nat.choose_pos (Nat.sub_le ..)
  have form x : shared K x=score (d x) := by
    let U := (univ : Finset X) \ univ.image x
    have eq : (univ.powersetCard (N-K)).filter (fun A : Finset X ↦ Disjoint A (univ.image x))=
        U.powersetCard (N-K) := by
      ext A; simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
      constructor
      · rintro ⟨sz,avoid⟩
        exact ⟨fun a ha ↦ mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp avoid ha⟩,sz⟩
      · rintro ⟨sub,sz⟩; exact ⟨sz,disjoint_left.mpr fun a ha ↦ (mem_sdiff.mp (sub ha)).2⟩
    dsimp [shared,score,d]
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul,card_powersetCard,card_powersetCard]
    dsimp [U,N]; rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have anti : Antitone score := by
    intro a b le; dsimp [score]; apply div_le_div_of_nonneg_right _ norm.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le_sub_left le N)
  have impossible x (h : K<d x) : shared K x=0 := by
    have bound : d x ≤ N := card_le_univ _
    rw [form]; dsimp [score]; rw [Nat.choose_eq_zero_of_lt (show N-d x < N-K by omega)]; simp
  have good : gain test=∑ x : Fin t → X,max (score (d x)-fresh) 0 := by
    dsimp [gain,test]; rw [sum_filter]; apply sum_congr rfl; intro x _; rw [form]
    by_cases h : fresh < score (d x) <;> simp [h,max_def]
  refine ⟨form,anti,impossible,?_,good⟩; intro A; rw [good]; dsimp [gain]
  calc ∑ x ∈ A,(shared K x-fresh) ≤ ∑ x ∈ A,max (score (d x)-fresh) 0 :=
         sum_le_sum (fun x _ ↦ (form x) ▸ le_max_left ..)
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ ↦ le_max_right ..

end MathlibExt.Probability.ReusedFlatSupportTest
