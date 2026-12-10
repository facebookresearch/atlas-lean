/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.SmallDeltaSystem

/-!
# Tests of the Δ-system lemma for families of small sets

## Main results

* `MathlibExtTest.SetTheory.SmallDeltaSystem.exists_deltaSystem_of_finite` derives the
  uncountable finite-set Δ-system lemma, including finiteness of its root.
* `MathlibExtTest.SetTheory.SmallDeltaSystem.exists_deltaSystem_of_countablyInfinite`
  applies the theorem to countably infinite members and proves that the root is countable,
  without assuming that the size bound is regular.

The private lemma `MathlibExtTest.SetTheory.SmallDeltaSystem.countable_small_subsets` verifies
the small-subset hypothesis for `κ = ℵ₀` and `μ = ℵ₁`. Both corollaries require large families,
so their pairwise intersection conditions are nonvacuous.

## References

* J. D. Monk, *Notes on Set Theory*, July 22, 2024, Chapter 24, Theorem 24.3
  and its proof; Theorem 24.4 gives the indexed form,
  <https://euclid.colorado.edu/~monkd/full.pdf>.
-/

@[expose] public section

open Cardinal Set

namespace MathlibExtTest.SetTheory.SmallDeltaSystem

universe u

private theorem countable_small_subsets {β : Ordinal.{u}} (hβ : β < (ℵ₁ : Cardinal).ord) :
    #{s : Set β.ToType | #s < ℵ₀} < ℵ₁ := by
  classical
  have : Countable β.ToType := mk_le_aleph0_iff.mp (by
    rw [Cardinal.mk_toType]
    exact lt_aleph_one_iff.mp (Cardinal.lt_ord.mp hβ))
  apply lt_aleph_one_iff.mpr
  rw [le_aleph0_iff_set_countable]
  simpa only [lt_aleph0_iff_set_finite] using
    (Set.Countable.ofPred_finite (α := β.ToType))

/-- `MathlibExtTest.SetTheory.SmallDeltaSystem.exists_deltaSystem_of_finite` extracts an
`ℵ₁`-sized Δ-system with a finite root from an uncountable family of finite sets. -/
theorem exists_deltaSystem_of_finite {α : Type u} (A : Set (Set α))
    (hfinite : ∀ s ∈ A, s.Finite) (hsize : ℵ₁ ≤ #A) :
    ∃ B ⊆ A, #B = ℵ₁ ∧ ∃ r : Set α, r.Finite ∧ MetaMathlibExt.IsDeltaSystem B r := by
  classical
  obtain ⟨B, hBA, hB, r, hr⟩ :=
    MathlibExt.SetTheory.DeltaSystemWanted.exists_deltaSystem_of_isRegular_of_small_subsets
      le_rfl aleph0_lt_aleph_one isRegular_aleph_one (fun _ => countable_small_subsets)
      A (fun s hs => lt_aleph0_iff_set_finite.mpr (hfinite s hs)) hsize
  have hBI : B.Infinite := by
    rw [← infinite_coe_iff, Cardinal.infinite_iff, hB]
    exact aleph0_lt_aleph_one.le
  obtain ⟨s, hs, t, ht, hst⟩ := hBI.nontrivial
  refine ⟨B, hBA, hB, r, (hfinite s (hBA hs)).subset ?_, hr⟩
  rw [← hr hs ht hst]
  exact inter_subset_left

/-- `MathlibExtTest.SetTheory.SmallDeltaSystem.exists_deltaSystem_of_countablyInfinite`
extracts a Δ-system with a countable root from a large family of countably infinite sets,
using the small-subset hypothesis for a possibly singular `κ`. -/
theorem exists_deltaSystem_of_countablyInfinite {α : Type u} {κ μ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hκμ : κ < μ) (hreg : μ.IsRegular)
    (hsubsets : ∀ β : Ordinal.{u}, β < μ.ord →
      #{s : Set β.ToType | #s < κ} < μ)
    (A : Set (Set α)) (hcount : ∀ s ∈ A, #s = ℵ₀) (hsize : μ ≤ #A) :
    ∃ B ⊆ A, #B = μ ∧ ∃ r : Set α, r.Countable ∧ MetaMathlibExt.IsDeltaSystem B r := by
  classical
  obtain ⟨B, hBA, hB, r, hr⟩ :=
    MathlibExt.SetTheory.DeltaSystemWanted.exists_deltaSystem_of_isRegular_of_small_subsets
      hκ.le hκμ hreg hsubsets A (fun s hs => by rw [hcount s hs]; exact hκ) hsize
  have hBI : B.Infinite := by
    rw [← infinite_coe_iff, Cardinal.infinite_iff, hB]
    exact hreg.aleph0_le
  obtain ⟨s, hs, t, ht, hst⟩ := hBI.nontrivial
  have hcs : s.Countable := le_aleph0_iff_set_countable.mp (hcount s (hBA hs)).le
  refine ⟨B, hBA, hB, r, hcs.mono ?_, hr⟩
  rw [← hr hs ht hst]
  exact inter_subset_left

end MathlibExtTest.SetTheory.SmallDeltaSystem

end
