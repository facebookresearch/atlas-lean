/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Card

/-!
# The triple-cover count in the RF reduction

A lost branch split contributes one unit to the half-distance budget. A label
not covered by the lost branches contributes four units from its two pairs of
cherries. The count below derives exact coverage from this budget; it is
independent of how the leaf bijection matches individual copies.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

/-- **The branch budget forces an exact cover.**
A budget of `q` for lost branches and four units for each uncovered element
forces the lost triple branches to form an exact cover of a `3q`-element ground set.
The argument is derived here for the unit-marker construction.

Source: derived here. -/
theorem exactTripleCover_of_branchBound {ι U : Type*} [DecidableEq U]
    (ground : Finset U) (q : ℕ) (triple : ι → Finset U) (broken : Finset ι)
    (hsize : ground.card = 3 * q) (hthree : ∀ i ∈ broken, (triple i).card = 3)
    (hsub : ∀ i ∈ broken, triple i ⊆ ground)
    (hcost : broken.card + 4 * (ground \ ((broken.sigma triple).image Sigma.snd)).card ≤ q) :
    broken.card = q ∧ ∀ u ∈ ground, ∃! i, i ∈ broken ∧ u ∈ triple i := by
  classical
  let incidence := broken.sigma triple
  let covered := incidence.image Sigma.snd
  change broken.card + 4 * (ground \ covered).card ≤ q at hcost
  have hinc : incidence.card = 3 * broken.card := by
    rw [Finset.card_sigma, Finset.sum_congr rfl hthree]
    simp [Nat.mul_comm]
  have hin : covered ⊆ ground := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact hsub p.1 (Finset.mem_sigma.mp hp).1 (Finset.mem_sigma.mp hp).2
  have hsum : (ground \ covered).card + covered.card = 3 * q :=
    (Finset.card_sdiff_add_card_eq_card hin).trans hsize
  have hcov : covered.card ≤ 3 * broken.card := Finset.card_image_le.trans_eq hinc
  have hb : broken.card = q := by omega
  have hzero : (ground \ covered).card = 0 := by omega
  have hcovered : covered = ground := by
    apply Finset.Subset.antisymm hin
    intro v hv
    by_contra h
    have hm := Finset.mem_sdiff.mpr ⟨hv, h⟩
    rw [Finset.card_eq_zero.mp hzero] at hm
    exact Finset.notMem_empty _ hm
  have hsnd : Set.InjOn Sigma.snd (incidence : Set (Σ _ : ι, U)) := by
    apply Finset.card_image_iff.mp
    change covered.card = incidence.card
    rw [hcovered, hinc, hsize, hb]
  refine ⟨hb, fun v hv => ?_⟩
  have hvc : v ∈ covered := hcovered.symm ▸ hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hvc
  refine ⟨p.1, Finset.mem_sigma.mp hp, fun j hj => ?_⟩
  have hq : (⟨j, p.2⟩ : Σ _ : ι, U) ∈ incidence := Finset.mem_sigma.mpr hj
  exact congrArg Sigma.fst (hsnd (x₁ := ⟨j, p.2⟩) (x₂ := p) hq hp rfl)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
