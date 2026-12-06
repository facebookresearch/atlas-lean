/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraInfiniteProduct

/-!
# Eventual uniform bounds for reduction of products

The comparison from the reduction of a product to the product of the reductions is
injective exactly when a single exponent kills all nilpotents outside finitely many factors.
The exceptional factors need not have internal bounds: for each tuple, there are only
finitely many additional exponents to absorb. Conversely, if every exponent fails at
infinitely many indices, distinct indices can witness failure for successive exponents.
-/

@[expose] public section

namespace CommAlgCat

universe u v w

variable {R : Type u} [CommRing R] {ι : Type v} (A : ι → CommAlgCat.{w} R)

/-- The factors that contain a nilpotent not killed by the proposed exponent. -/
def nilpotenceExceptionalIndices (n : ℕ) : Set ι :=
  { i | ∃ a : A i, IsNilpotent a ∧ a ^ n ≠ 0 }

private theorem exists_unbounded_nilpotent_tuple
    (h : ∀ n, (nilpotenceExceptionalIndices A n).Infinite) :
    ∃ (p : ℕ ↪ ι) (a : ∀ i, A i), (∀ i, IsNilpotent (a i)) ∧
      (∀ n, (a (p n)) ^ n ≠ 0) ∧ ∀ i ∉ Set.range p, a i = 0 := by
  classical
  choose next hnext hnew using fun (n : ℕ) (used : Finset ι) ↦ (h n).exists_notMem_finset used
  let used : ℕ → Finset ι := Nat.rec ∅ (fun n s ↦ insert (next n s) s)
  let pick (n : ℕ) := next n (used n)
  have hstep (n : ℕ) : used (n + 1) = insert (pick n) (used n) := rfl
  have hmono : Monotone used := monotone_nat_of_le_succ fun n ↦ by
    rw [hstep]
    exact Finset.subset_insert _ _
  have hinj : Function.Injective pick := Function.Injective.of_lt_imp_ne fun n m hnm hnm' ↦ by
    have hn : pick n ∈ used (n + 1) := by rw [hstep]; exact Finset.mem_insert_self _ _
    have hm := hmono (Nat.succ_le_of_lt hnm) hn
    have hm' : pick m ∈ used m := hnm' ▸ hm
    exact hnew m (used m) hm'
  let p : ℕ ↪ ι := ⟨pick, hinj⟩
  have hcoord (i : ι) : ∃ a : A i, IsNilpotent a ∧
      (∀ n, p n = i → a ^ n ≠ 0) ∧ (i ∉ Set.range p → a = 0) := by
    by_cases hi : i ∈ Set.range p
    · obtain ⟨n, rfl⟩ := hi
      obtain ⟨a, ha, hpow⟩ := hnext n (used n)
      exact ⟨a, ha, fun m hm ↦ (p.injective hm).symm ▸ hpow,
        fun hn ↦ (hn ⟨n, rfl⟩).elim⟩
    · exact ⟨0, IsNilpotent.zero, fun n hn ↦ (hi ⟨n, hn⟩).elim, fun _ ↦ rfl⟩
  choose a ha hpow hz using hcoord
  exact ⟨p, a, ha, fun n ↦ hpow (p n) n rfl, hz⟩

/-- The product reduction comparison is injective precisely when there is a common
nilpotence exponent for all nilpotents in all but finitely many factors. -/
theorem reductionPiMap_injective_iff_finite_exceptional_indices :
    Function.Injective (reductionPiMap A) ↔
      ∃ n : ℕ, (nilpotenceExceptionalIndices A n).Finite := by
  rw [reductionPiMap_injective_iff]
  constructor
  · intro hinj
    by_contra h
    have hi (n : ℕ) : (nilpotenceExceptionalIndices A n).Infinite := fun hn ↦ h ⟨n, hn⟩
    obtain ⟨p, a, ha, hpow, _⟩ := exists_unbounded_nilpotent_tuple A hi
    obtain ⟨n, hn⟩ := hinj a ha
    exact hpow n (hn (p n))
  · rintro ⟨n, hs⟩ a ha
    classical
    choose e he using ha
    let s := hs.toFinset
    refine ⟨max n (s.sup e), fun i ↦ ?_⟩
    by_cases hi : i ∈ s
    · exact pow_eq_zero_of_le
        ((Finset.le_sup (f := e) hi).trans (le_max_right _ _)) (he i)
    · have hk : (a i) ^ n = 0 := by
        by_contra hne
        exact hi (hs.mem_toFinset.mpr ⟨a i, ⟨e i, he i⟩, hne⟩)
      exact pow_eq_zero_of_le (le_max_left _ _) hk

end CommAlgCat
