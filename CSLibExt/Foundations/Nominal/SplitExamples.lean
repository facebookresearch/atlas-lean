/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.Splits
public import Mathlib.Algebra.Group.Pointwise.Set.Lattice

/-!
# Common tools for the split examples

Section 6.1 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021) gives three examples of families of
sets and their splits (Examples 6, 7 and 8). This module collects the facts about
`Cslib.Nominal.IsSplitOn` and `Cslib.Nominal.HasAtMostOrbits` that those examples share, for an
arbitrary group acting on the carrier, so that they apply both to equality atoms
(`Equiv.Perm Atom`) and to the ordered atoms `(ℚ, ≤)` (`ℚ ≃o ℚ`).

## Main definitions

* `Cslib.Nominal.splitSet ℱ`: the set of splits `(U, V)` of a family `ℱ` on the whole carrier.

## Main results

* `IsSplitOn.symm`: the two sides of a split can be swapped.
* `isSplit_smul_of_invariant`, `smul_splitSet`: splits of an invariant family are permuted by the
  action.
* `HasAtMostOrbits.card_le_of_invariant`: an invariant function taking `n` distinct values on a
  set forces at least `n` orbit representatives.
* `not_hasAtMostOrbits_of_infinite_image`: an invariant function with infinitely many values on a
  set rules out every finite orbit bound.
* `OrbitFinite.exists_hasAtMostOrbits`: an orbit-finite set has finitely many orbits under the
  whole group, without any invariance assumption.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 6.1.
-/

@[expose] public section

namespace Cslib.Nominal

open scoped Pointwise

section Common

variable {G X Y A : Type*} [Group G] [MulAction G X]

/-- The two sides of a split can be swapped. -/
theorem IsSplitOn.symm {D : Set X} {ℱ : Set (Set X)} {U V : Set X}
    (h : IsSplitOn D ℱ U V) : IsSplitOn D ℱ V U :=
  ⟨by rw [Set.union_comm]; exact h.1, h.2.1.symm, h.2.2.2, h.2.2.1⟩

/-- A finite union of members of an invariant family, moved by `g`, is again such a union. -/
theorem exists_finset_smul_biUnion {ℱ : Set (Set X)}
    (hℱ : ∀ (g : G) {F : Set X}, F ∈ ℱ → g • F ∈ ℱ) (g : G) {W : Set X}
    {𝒲 : Finset (Set X)} (hsub : (↑𝒲 : Set (Set X)) ⊆ ℱ) (heq : ⋃ F ∈ 𝒲, F = W) :
    ∃ 𝒲' : Finset (Set X), (↑𝒲' : Set (Set X)) ⊆ ℱ ∧ ⋃ F ∈ 𝒲', F = g • W := by
  classical
  refine ⟨𝒲.image (g • ·), ?_, ?_⟩
  · intro H hH
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hH)
    exact hℱ g (hsub hF)
  · rw [Finset.set_biUnion_finset_image, ← heq, Set.smul_set_iUnion₂]

/-- Splits of an invariant family are moved to splits by the action. -/
theorem isSplitOn_smul {ℱ : Set (Set X)} (hℱ : ∀ (g : G) {F : Set X}, F ∈ ℱ → g • F ∈ ℱ)
    (g : G) {D U V : Set X} (h : IsSplitOn D ℱ U V) :
    IsSplitOn (g • D) ℱ (g • U) (g • V) := by
  obtain ⟨hUV, hdisj, ⟨𝒰, h𝒰sub, h𝒰eq⟩, ⟨𝒱, h𝒱sub, h𝒱eq⟩⟩ := h
  exact ⟨by rw [← Set.smul_set_union, hUV],
    Set.disjoint_image_of_injective (MulAction.injective g) hdisj,
    exists_finset_smul_biUnion hℱ g h𝒰sub h𝒰eq, exists_finset_smul_biUnion hℱ g h𝒱sub h𝒱eq⟩

/-- Splits on the whole carrier of an invariant family are moved to splits by the action. -/
theorem isSplit_smul_of_invariant {ℱ : Set (Set X)}
    (hℱ : ∀ (g : G) {F : Set X}, F ∈ ℱ → g • F ∈ ℱ) (g : G) {U V : Set X}
    (h : IsSplit ℱ U V) : IsSplit ℱ (g • U) (g • V) := by
  have h' := isSplitOn_smul hℱ g h
  rwa [Set.smul_set_univ] at h'

/-- The set of splits `(U, V)` of a family `ℱ` on the whole carrier. -/
def splitSet (ℱ : Set (Set X)) : Set (Set X × Set X) :=
  {p | IsSplit ℱ p.1 p.2}

/-- The set of splits of an invariant family is invariant. -/
theorem smul_splitSet {ℱ : Set (Set X)} (hℱ : ∀ (g : G) {F : Set X}, F ∈ ℱ → g • F ∈ ℱ)
    (g : G) : g • splitSet ℱ = splitSet ℱ := by
  ext p
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  refine ⟨fun h => ?_, fun h => isSplit_smul_of_invariant hℱ g⁻¹ h⟩
  have h' := isSplit_smul_of_invariant hℱ g h
  change IsSplit ℱ (g • (g⁻¹ • p)).1 (g • (g⁻¹ • p)).2 at h'
  rwa [smul_inv_smul] at h'

/-- If `f` is invariant under the action and takes every value of a finite set `T` on `K`, then
every orbit bound for `K` is at least `T.card`. -/
theorem HasAtMostOrbits.card_le_of_invariant {K : Set X} {l : ℕ}
    (h : HasAtMostOrbits G K l) (f : X → Y) (hf : ∀ (g : G) (x : X), f (g • x) = f x)
    {T : Finset Y} (hT : (↑T : Set Y) ⊆ f '' K) : T.card ≤ l := by
  classical
  obtain ⟨reps, hcard, -, hcov⟩ := h
  have hsub : T ⊆ reps.image f := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hT (Finset.mem_coe.mpr hy)
    obtain ⟨r, hr, g, rfl⟩ := hcov x hx
    exact Finset.mem_image.mpr ⟨r, hr, (hf g r).symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard)

/-- If an invariant function takes infinitely many values on `K`, then `K` has no finite orbit
bound. -/
theorem not_hasAtMostOrbits_of_infinite_image {K : Set X} (f : X → Y)
    (hf : ∀ (g : G) (x : X), f (g • x) = f x) (hinf : (f '' K).Infinite) (l : ℕ) :
    ¬HasAtMostOrbits G K l := by
  classical
  rintro ⟨reps, -, -, hcov⟩
  apply hinf
  refine (reps.image f).finite_toSet.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, g, rfl⟩ := hcov x hx
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, hr, (hf g r).symm⟩)

/-- An orbit-finite set has finitely many orbits under the whole group. Unlike
`orbitFinite_iff_exists_hasAtMostOrbits`, this direction needs no invariance assumption. -/
theorem OrbitFinite.exists_hasAtMostOrbits [MulAction G A] {K : Set X}
    (h : OrbitFinite G A K) : ∃ l, HasAtMostOrbits G K l := by
  obtain ⟨S, -, reps, hfin, hsub, hcov⟩ := h
  refine ⟨hfin.toFinset.card, hfin.toFinset, le_rfl, ?_, ?_⟩
  · intro x hx
    exact hsub (hfin.mem_toFinset.mp (Finset.mem_coe.mp hx))
  · intro x hx
    obtain ⟨y, hy, g, rfl⟩ := hcov x hx
    exact ⟨y, hfin.mem_toFinset.mpr hy, g.1, rfl⟩

/-- A set without any finite orbit bound under the whole group is not orbit-finite. -/
theorem not_orbitFinite_of_forall_not_hasAtMostOrbits [MulAction G A] {K : Set X}
    (h : ∀ l, ¬HasAtMostOrbits G K l) : ¬OrbitFinite G A K := fun hK =>
  let ⟨l, hl⟩ := hK.exists_hasAtMostOrbits
  h l hl

end Common

end Cslib.Nominal
