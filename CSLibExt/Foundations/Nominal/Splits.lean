/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.EqualityAtoms
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Splits of orbit-finite families over equality atoms

This module formalizes the abstract nominal combinatorics in Section 6 of Klin, Lasota, and
Toruńczyk (FoSSaCS 2021): for an equivariant, orbit-finite family `ℱ` of finitely supported
subsets of a nominal set `X` over equality atoms, the set of *splits* of `ℱ` — partitions
`(U, V)` of `X` into two finite unions of members of `ℱ` — is again orbit-finite, with explicit
computable bounds on both the maximal support size and the number of orbits.

## Main definitions

* `Cslib.Nominal.FSSet Atom X`: the nominal powerset of finitely supported subsets of `X` under
  `Equiv.Perm Atom`.
* `Cslib.Nominal.IsSplitOn D ℱ U V` and `Cslib.Nominal.IsSplit ℱ U V`: partitions `(U, V)` of a
  carrier into two finite unions of elements from `ℱ`.
* `Cslib.Nominal.splitSupportBound`, `Cslib.Nominal.splitOrbitBound`: explicit computable bounds
  from Lemmas 3 and 1.

## Main results

* `exists_support_of_isSplitOn`: **Lemma 3** of Klin, Lasota, and Toruńczyk (2021) — every split
  over `Atoms_C` has a support of size bounded solely by `dim(𝒰) + dim(𝒱)`, the orbit count `l`
  of `ℱ`, and `dim(ℱ)`.
* `splits_support_card_le`, `hasAtMostOrbits_splits`, `orbitFinite_splits`: **Lemma 1** of Klin,
  Lasota, and Toruńczyk (2021) — the set of splits of an equivariant, orbit-finite family of
  finitely supported subsets is equivariant and orbit-finite, with explicit computable bounds.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Lemmas 1 and 3.
-/

@[expose] public section

namespace Cslib.Nominal

open scoped Pointwise

/-! ### The finitely supported powerset -/

section FSSet

variable {Atom X : Type*} [DecidableEq Atom] [MulAction (Equiv.Perm Atom) X]

/-- A finitely supported subset of `X` under the full permutation group `Equiv.Perm Atom`. -/
@[ext]
structure FSSet (Atom X : Type*) [DecidableEq Atom] [MulAction (Equiv.Perm Atom) X] where
  /-- The underlying set of elements. -/
  carrier : Set X
  /-- Existence of a finite support under `Equiv.Perm Atom`. -/
  finiteSupport : ∃ S : Finset Atom, MulAction.Supports (Equiv.Perm Atom) (S : Set Atom) carrier

namespace FSSet

instance : MulAction (Equiv.Perm Atom) (FSSet Atom X) where
  smul π F :=
    { carrier := π • F.carrier
      finiteSupport := by
        obtain ⟨S, hS⟩ := F.finiteSupport
        exact ⟨S.image π, supports_image_perm hS π⟩ }
  one_smul F := FSSet.ext (one_smul _ F.carrier)
  mul_smul π σ F := FSSet.ext (mul_smul π σ F.carrier)

@[simp]
theorem smul_carrier (π : Equiv.Perm Atom) (F : FSSet Atom X) :
    (π • F).carrier = π • F.carrier := rfl

@[simp]
theorem fixingPerm_smul_carrier {C : Finset Atom} (π : FixingPerm Atom C) (F : FSSet Atom X) :
    (π • F).carrier = π.1 • F.carrier := rfl

instance : PermNominalSet Atom (FSSet Atom X) where
  finiteSupport F := F.finiteSupport.imp fun _ hS π hπ => FSSet.ext (hS π hπ)

/-- Support of `F : FSSet Atom X` coincides with support of its underlying set `F.carrier`. -/
theorem supports_iff_carrier {S : Finset Atom} {F : FSSet Atom X} :
    MulAction.Supports (Equiv.Perm Atom) (S : Set Atom) F ↔
      MulAction.Supports (Equiv.Perm Atom) (S : Set Atom) F.carrier :=
  ⟨fun h π hπ => congrArg FSSet.carrier (h π hπ), fun h π hπ => FSSet.ext (h π hπ)⟩

/-- Support of `F : FSSet Atom X` under `FixingPerm Atom C` coincides with support of its carrier.
-/
theorem supports_fixingPerm_iff_carrier {C S : Finset Atom} {F : FSSet Atom X} :
    MulAction.Supports (FixingPerm Atom C) (S : Set Atom) F ↔
      MulAction.Supports (FixingPerm Atom C) (S : Set Atom) F.carrier :=
  ⟨fun h π hπ => congrArg FSSet.carrier (h π hπ), fun h π hπ => FSSet.ext (h π hπ)⟩

/-- Intersecting a finitely supported set with a `FixingPerm Atom C`-invariant set `D` yields a
finitely supported set whose relative support over `C` does not grow. -/
def interInvariant (C : Finset Atom) (D : Set X)
    (hD : ∀ π : FixingPerm Atom C, π.1 • D = D) (F : FSSet Atom X) : FSSet Atom X where
  carrier := F.carrier ∩ D
  finiteSupport := by
    obtain ⟨S, hS⟩ := F.finiteSupport
    refine ⟨S ∪ C, fun π hπ => ?_⟩
    have hπC : π ∈ fixingSubgroup (Equiv.Perm Atom) (C : Set Atom) :=
      mem_fixingPerm_iff.mpr fun c hc => hπ (Finset.mem_coe.mpr (Finset.mem_union_right _ hc))
    have hF : π • F.carrier = F.carrier :=
      hS π (fun {a} ha => hπ (Finset.mem_coe.mpr (Finset.mem_union_left _ ha)))
    rw [Set.smul_set_inter, hF, hD ⟨π, hπC⟩]

@[simp]
theorem interInvariant_carrier (C : Finset Atom) (D : Set X)
    (hD : ∀ π : FixingPerm Atom C, π.1 • D = D) (F : FSSet Atom X) :
    (F.interInvariant C D hD).carrier = F.carrier ∩ D := rfl

theorem interInvariant_smul (C : Finset Atom) (D : Set X)
    (hD : ∀ π : FixingPerm Atom C, π.1 • D = D) (π : FixingPerm Atom C) (F : FSSet Atom X) :
    (π • F).interInvariant C D hD = π • F.interInvariant C D hD := by
  ext x
  change x ∈ (π.1 • F.carrier) ∩ D ↔ x ∈ π.1 • (F.carrier ∩ D)
  rw [Set.smul_set_inter, hD π]

theorem suppOver_interInvariant_subset [Infinite Atom] (C : Finset Atom) (D : Set X)
    (hD : ∀ π : FixingPerm Atom C, π.1 • D = D) (F : FSSet Atom X) :
    suppOver (Atom := Atom) C (F.interInvariant C D hD) ⊆ suppOver (Atom := Atom) C F := by
  apply suppOver_subset
  intro π hπ
  ext x
  have hF : π.1 • F.carrier = F.carrier :=
    congrArg FSSet.carrier (suppOver_supports (Atom := Atom) C F π hπ)
  change x ∈ π.1 • (F.carrier ∩ D) ↔ x ∈ F.carrier ∩ D
  rw [Set.smul_set_inter, hF, hD π]

end FSSet

end FSSet

/-! ### Splits, fresh orbits, and computable bounds -/

section Splits

variable {Atom X : Type*} [DecidableEq Atom]

/-- `(U, V)` is a split of a family `ℱ` on a carrier `D` when `U` and `V` partition `D` and each
is a finite union of members of `ℱ`. -/
def IsSplitOn (D : Set X) (ℱ : Set (Set X)) (U V : Set X) : Prop :=
  U ∪ V = D ∧ Disjoint U V ∧
    (∃ 𝒰 : Finset (Set X), (↑𝒰 : Set (Set X)) ⊆ ℱ ∧ ⋃ F ∈ 𝒰, F = U) ∧
    (∃ 𝒱 : Finset (Set X), (↑𝒱 : Set (Set X)) ⊆ ℱ ∧ ⋃ F ∈ 𝒱, F = V)

/-- A split of a family `ℱ` of subsets of `X` on the whole carrier `X`. -/
abbrev IsSplit (ℱ : Set (Set X)) (U V : Set X) : Prop :=
  IsSplitOn (Set.univ : Set X) ℱ U V

/-- Explicit computable upper bound on the support size of a split in Lemma 3, for a bound `k` on
the sum of the two witnessing subfamilies' dimensions, an orbit-count bound `l`, and a dimension
bound `d`: `splitSupportBound 0 l d = 0` and
`splitSupportBound (k + 1) l d = l * (d + splitSupportBound k (l * (d + 1) ^ d) d)`. -/
def splitSupportBound : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, l, d => l * (d + splitSupportBound k (l * (d + 1) ^ d) d)

/-- Explicit computable upper bound `2 ^ (l * (splitSupportBound (2 * d) l d + 1) ^ d)` on the
number of orbits of splits in Lemma 1, for an orbit-count bound `l` and dimension bound `d`. -/
def splitOrbitBound (l d : ℕ) : ℕ :=
  2 ^ (l * (splitSupportBound (2 * d) l d + 1) ^ d)

variable [Infinite Atom] [MulAction (Equiv.Perm Atom) X] [PermNominalSet Atom X]

omit [DecidableEq Atom] [Infinite Atom] [PermNominalSet Atom X] in
/-- Distributing pointwise set action over a bounded union. -/
private theorem smul_set_biUnion {ι : Type*} (π : Equiv.Perm Atom) (s : Finset ι)
    (f : ι → Set X) :
    π • (⋃ i ∈ s, f i) = ⋃ i ∈ s, π • f i := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [Set.mem_iUnion, exists_prop, Set.mem_smul_set_iff_inv_smul_mem]

omit [DecidableEq Atom] [Infinite Atom] [PermNominalSet Atom X] in
/-- If `U` and `V` partition `Set.univ`, then `V = Uᶜ`. -/
theorem eq_compl_of_partition {U V : Set X} (hUV : U ∪ V = Set.univ)
    (hdisj : Disjoint U V) : V = Uᶜ := by
  ext x
  simp only [Set.mem_compl_iff]
  constructor
  · intro hxV hxU
    exact Set.disjoint_left.mp hdisj hxU hxV
  · intro hxU
    have hx : x ∈ U ∪ V := hUV ▸ Set.mem_univ x
    exact hx.resolve_left hxU

omit [Infinite Atom] [PermNominalSet Atom X] in
/-- Equivariance of `IsSplit` for an equivariant family `ℱ`. -/
theorem isSplit_smul {ℱ : Set (FSSet Atom X)}
    (hℱinv : ∀ π : Equiv.Perm Atom, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ)
    (π : Equiv.Perm Atom) {U V : Set X} (h : IsSplit (FSSet.carrier '' ℱ) U V) :
    IsSplit (FSSet.carrier '' ℱ) (π • U) (π • V) := by
  classical
  have hfin : ∀ {W : Set X} (𝒲 : Finset (Set X)),
      (↑𝒲 : Set (Set X)) ⊆ FSSet.carrier '' ℱ → (⋃ F ∈ 𝒲, F) = W →
      ∃ 𝒲' : Finset (Set X), (↑𝒲' : Set (Set X)) ⊆ FSSet.carrier '' ℱ ∧ (⋃ F ∈ 𝒲', F) = π • W := by
    intro W 𝒲 hsub heq
    refine ⟨𝒲.image (π • ·), ?_, ?_⟩
    · intro H hH
      obtain ⟨F', hF', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hH)
      obtain ⟨F, hF, rfl⟩ := hsub hF'
      exact ⟨π • F, hℱinv π hF, rfl⟩
    · rw [← heq, smul_set_biUnion]
      ext x
      simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
      exact ⟨fun ⟨_, ⟨F, hF, rfl⟩, hx⟩ => ⟨F, hF, hx⟩, fun ⟨F, hF, hx⟩ => ⟨π • F, ⟨F, hF, rfl⟩, hx⟩⟩
  obtain ⟨hUV, hdisj, ⟨𝒰, h𝒰sub, h𝒰eq⟩, ⟨𝒱, h𝒱sub, h𝒱eq⟩⟩ := h
  exact ⟨by rw [← Set.smul_set_union, hUV, Set.smul_set_univ],
    Set.disjoint_image_of_injective (MulAction.injective π) hdisj,
    hfin 𝒰 h𝒰sub h𝒰eq, hfin 𝒱 h𝒱sub h𝒱eq⟩

omit [DecidableEq Atom] [Infinite Atom] [PermNominalSet Atom X] in
/-- If `U` and `V` partition a `FixingPerm Atom C`-invariant set `D`, then any `FixingPerm Atom C`-
support of `U` also supports `V`. -/
private theorem supports_compl_of_partition {C S : Finset Atom} {D U V : Set X}
    (hD : ∀ π : FixingPerm Atom C, π.1 • D = D)
    (hUV : U ∪ V = D) (hdisj : Disjoint U V)
    (hU : MulAction.Supports (FixingPerm Atom C) (S : Set Atom) U) :
    MulAction.Supports (FixingPerm Atom C) (S : Set Atom) V := by
  intro π hπ
  have hπU : π.1 • U = U := hU π hπ
  have hπD : π.1 • D = D := hD π
  have hmemV : ∀ x, x ∈ V ↔ x ∈ D ∧ x ∉ U := by
    intro x
    constructor
    · intro hxV
      exact ⟨hUV ▸ Or.inr hxV, fun hxU => Set.disjoint_left.mp hdisj hxU hxV⟩
    · rintro ⟨hxD, hxU⟩
      rw [← hUV] at hxD
      exact hxD.resolve_left hxU
  ext x
  change x ∈ π.1 • V ↔ x ∈ V
  rw [Set.mem_smul_set_iff_inv_smul_mem, hmemV, hmemV]
  have h1 : π.1⁻¹ • x ∈ D ↔ x ∈ D := by
    rw [← Set.mem_smul_set_iff_inv_smul_mem, hπD]
  have h2 : π.1⁻¹ • x ∈ U ↔ x ∈ U := by
    rw [← Set.mem_smul_set_iff_inv_smul_mem, hπU]
  rw [h1, h2]

/-- The set `F♯` from Section 6.2 of Klin, Lasota, and Toruńczyk (2021): the `FixingPerm Atom C`-
closure of all elements of `F` whose relative least support over `C` is disjoint from that of `F`.
-/
def freshOrbit (C : Finset Atom) (F : FSSet Atom X) : Set X :=
  {z : X | ∃ (π : FixingPerm Atom C) (y : X), y ∈ F.carrier ∧
    Disjoint (suppOver (Atom := Atom) C y) (suppOver (Atom := Atom) C F) ∧ π • y = z}

/-- `F♯` is contained in any `FixingPerm Atom C`-invariant superset of `F`. -/
theorem freshOrbit_subset {C : Finset Atom} {D : Set X}
    (hD : ∀ π : FixingPerm Atom C, π.1 • D = D) {F : FSSet Atom X} (hFD : F.carrier ⊆ D) :
    freshOrbit C F ⊆ D := by
  rintro z ⟨π, y, hyF, -, rfl⟩
  have hmem : π.1 • y ∈ π.1 • D := Set.smul_mem_smul_set (hFD hyF)
  rwa [hD π] at hmem

/-- `F♯` is `FixingPerm Atom C`-invariant. -/
theorem freshOrbit_invariant (C : Finset Atom) (F : FSSet Atom X) (π : FixingPerm Atom C) :
    π.1 • freshOrbit C F = freshOrbit C F := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨σ, y, hyF, hdisj, hσ⟩
    refine ⟨π * σ, y, hyF, hdisj, ?_⟩
    rw [mul_smul]
    change π.1 • (σ.1 • y) = z
    have hσ' : σ.1 • y = π.1⁻¹ • z := hσ
    rw [hσ', smul_inv_smul]
  · rintro ⟨σ, y, hyF, hdisj, rfl⟩
    refine ⟨π⁻¹ * σ, y, hyF, hdisj, ?_⟩
    change (π.1⁻¹ * σ.1) • y = π.1⁻¹ • (σ.1 • y)
    rw [mul_smul]

/-- `F♯` depends only on the `FixingPerm Atom C`-orbit of `F`. -/
theorem freshOrbit_smul (C : Finset Atom) (σ : FixingPerm Atom C) (F : FSSet Atom X) :
    freshOrbit C (σ • F) = freshOrbit C F := by
  ext z
  constructor
  · rintro ⟨π, y, hy, hdisj, rfl⟩
    rw [FSSet.fixingPerm_smul_carrier, Set.mem_smul_set_iff_inv_smul_mem] at hy
    refine ⟨π * σ, σ⁻¹ • y, hy, ?_, ?_⟩
    · have h1 : suppOver (Atom := Atom) C (σ⁻¹ • y) =
          (suppOver (Atom := Atom) C y).image (⇑σ.1⁻¹) := suppOver_smul C σ⁻¹ y
      have h2 : suppOver (Atom := Atom) C (σ • F) =
          (suppOver (Atom := Atom) C F).image σ.1 := suppOver_smul C σ F
      rw [h2] at hdisj
      rw [h1]
      refine Finset.disjoint_left.mpr fun a ha hb => ?_
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp ha
      exact Finset.disjoint_left.mp hdisj hb'
        (Finset.mem_image.mpr ⟨σ.1⁻¹ b, hb, σ.1.apply_symm_apply b⟩)
    · change (π.1 * σ.1) • (σ.1⁻¹ • y) = π.1 • y
      rw [mul_smul, smul_inv_smul]
  · rintro ⟨π, y, hy, hdisj, rfl⟩
    refine ⟨π * σ⁻¹, σ • y, ?_, ?_, ?_⟩
    · exact Set.smul_mem_smul_set hy
    · rw [suppOver_smul C σ y, suppOver_smul C σ F]
      refine Finset.disjoint_left.mpr fun a ha hb => ?_
      obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b₂, hb₂, hEq⟩ := Finset.mem_image.mp hb
      exact Finset.disjoint_left.mp hdisj hb₁ (σ.1.injective hEq ▸ hb₂)
    · change (π.1 * σ.1⁻¹) • (σ.1 • y) = π.1 • y
      rw [mul_smul, inv_smul_smul]

/-- `(F ∩ F♯)♯ = F♯`. -/
private theorem freshOrbit_inter_self (C : Finset Atom) (F : FSSet Atom X) :
    freshOrbit C (F.interInvariant C (freshOrbit C F) (freshOrbit_invariant C F)) =
      freshOrbit C F := by
  apply Set.Subset.antisymm
  · exact freshOrbit_subset (freshOrbit_invariant C F) Set.inter_subset_right
  · rintro z ⟨π, y, hyF, hdisj, rfl⟩
    have hySharp : y ∈ freshOrbit C F := ⟨1, y, hyF, hdisj, one_smul _ _⟩
    have hsub := FSSet.suppOver_interInvariant_subset C (freshOrbit C F)
      (freshOrbit_invariant C F) F
    exact ⟨π, y, ⟨hyF, hySharp⟩, Finset.disjoint_of_subset_right hsub hdisj, rfl⟩

/-- **Claim 1** in Lemma 3: if `𝒰 ∪ 𝒱` is a finite cover of `D`, then `D = ⋃_{F ∈ 𝒰 ∪ 𝒱} F♯`. -/
private theorem cover_by_freshOrbit {C : Finset Atom} {D : Set X}
    (hD : ∀ π : FixingPerm Atom C, π.1 • D = D)
    {𝒲 : Finset (FSSet Atom X)} (hcov : ∀ x ∈ D, ∃ F ∈ 𝒲, x ∈ F.carrier)
    (hsub : ∀ F ∈ 𝒲, F.carrier ⊆ D) :
    ⋃ F ∈ 𝒲, freshOrbit C F = D := by
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun F hF => freshOrbit_subset hD (hsub F hF)
  · intro x hxD
    let S : Finset Atom := 𝒲.biUnion fun F => suppOver (Atom := Atom) C F
    obtain ⟨τ, hτC, hτdisj⟩ := exists_finPerm_fixing_disjoint C (suppOver (Atom := Atom) C x) S
      (suppOver_disjoint C x)
    have hτmem : τ.1 ∈ fixingSubgroup (Equiv.Perm Atom) (C : Set Atom) :=
      mem_fixingPerm_iff.mpr hτC
    let π : FixingPerm Atom C := ⟨τ.1, hτmem⟩
    have hyD : π • x ∈ D := by
      have : π.1 • x ∈ π.1 • D := Set.smul_mem_smul_set hxD
      rwa [hD π] at this
    obtain ⟨F, hF𝒲, hyF⟩ := hcov (π • x) hyD
    refine Set.mem_iUnion₂.mpr ⟨F, hF𝒲, π⁻¹, π • x, hyF, ?_, inv_smul_smul π x⟩
    rw [suppOver_smul C π x]
    have hsubS : suppOver (Atom := Atom) C F ⊆ S := Finset.subset_biUnion_of_mem _ hF𝒲
    exact Finset.disjoint_of_subset_right hsubS hτdisj

/-- **Claim 2** in Lemma 3: when `D = F♯`, every `y ∈ D` whose relative support is disjoint from
that of `F` belongs to `F`. -/
private theorem mem_of_freshOrbit_eq_of_disjoint {C : Finset Atom} {F : FSSet Atom X}
    {y : X} (hy : y ∈ freshOrbit C F)
    (hdisj : Disjoint (suppOver (Atom := Atom) C y) (suppOver (Atom := Atom) C F)) :
    y ∈ F.carrier := by
  obtain ⟨π, x, hxF, hxdisj, rfl⟩ := hy
  let C' : Finset Atom := C ∪ suppOver (Atom := Atom) C F
  have hA_disj : Disjoint (suppOver (Atom := Atom) C x) C' :=
    Finset.disjoint_union_right.mpr ⟨suppOver_disjoint C x, hxdisj⟩
  have hπ_inj : Set.InjOn π.1 ((suppOver (Atom := Atom) C x : Finset Atom) : Set Atom) :=
    fun _ _ _ _ h => π.1.injective h
  have hπ_notC' : ∀ a ∈ suppOver (Atom := Atom) C x, π.1 a ∉ C' := by
    intro a ha hC'
    rcases Finset.mem_union.mp hC' with hC | hF
    · exact Finset.disjoint_left.mp (suppOver_disjoint C x) ha ((fixingPerm_mem_iff π a).mp hC)
    · have hmem : π.1 a ∈ suppOver (Atom := Atom) C (π • x) := by
        rw [suppOver_smul C π x]
        exact Finset.mem_image_of_mem π.1 ha
      exact Finset.disjoint_left.mp hdisj hmem hF
  obtain ⟨θ, hθC', hθA⟩ := exists_finPerm_fixing_of_injOn hA_disj hπ_inj hπ_notC'
  have hθC : θ.1 ∈ fixingSubgroup (Equiv.Perm Atom) (C : Set Atom) :=
    mem_fixingPerm_iff.mpr fun c hc => hθC' c (Finset.mem_union_left _ hc)
  let θ' : FixingPerm Atom C := ⟨θ.1, hθC⟩
  have hθx : θ' • x = π • x :=
    smul_eq_of_agree_on_suppOver (Atom := Atom) (C := C) fun a ha => hθA a ha
  have hθF : θ' • F = F := by
    apply suppOver_supports (Atom := Atom) C F θ'
    intro a ha
    exact hθC' a (Finset.mem_union_right _ ha)
  have hmem : θ' • x ∈ (θ' • F).carrier := Set.smul_mem_smul_set hxF
  rwa [hθx, hθF] at hmem

/-- **Claim 3** in Lemma 3: in the special case `D = F♯` with `F ⊆ U` and `U ∩ V = ∅`, every
nonempty `G ⊆ V` shares at least one atom of relative support with `F`. -/
private theorem not_disjoint_suppOver_of_disjoint_carrier {C : Finset Atom}
    {F G : FSSet Atom X}
    (hGF : G.carrier ⊆ freshOrbit C F) (hdisjFG : Disjoint F.carrier G.carrier)
    (hGne : G.carrier.Nonempty) :
    ¬Disjoint (suppOver (Atom := Atom) C F) (suppOver (Atom := Atom) C G) := by
  intro hsuppDisj
  obtain ⟨x, hxG⟩ := hGne
  let C' : Finset Atom := C ∪ suppOver (Atom := Atom) C G
  let A : Finset Atom := suppOver (Atom := Atom) C x \ suppOver (Atom := Atom) C G
  have hA_disj : Disjoint A C' :=
    Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset (suppOver_disjoint C x),
        Finset.sdiff_disjoint⟩
  obtain ⟨τ, hτC', hτF⟩ := exists_finPerm_fixing_disjoint C' A (suppOver (Atom := Atom) C F) hA_disj
  have hτC : τ.1 ∈ fixingSubgroup (Equiv.Perm Atom) (C : Set Atom) :=
    mem_fixingPerm_iff.mpr fun c hc => hτC' c (Finset.mem_union_left _ hc)
  let π : FixingPerm Atom C := ⟨τ.1, hτC⟩
  have hπG : π • G = G := by
    apply suppOver_supports (Atom := Atom) C G π
    intro a ha
    exact hτC' a (Finset.mem_union_right _ ha)
  have hyG : π • x ∈ G.carrier := by
    have hmem : π • x ∈ (π • G).carrier := Set.smul_mem_smul_set hxG
    rwa [hπG] at hmem
  have hySharp : π • x ∈ freshOrbit C F := hGF hyG
  have hyDisj : Disjoint (suppOver (Atom := Atom) C (π • x)) (suppOver (Atom := Atom) C F) := by
    rw [suppOver_smul C π x]
    refine Finset.disjoint_left.mpr fun b hb hbF => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    by_cases haG : a ∈ suppOver (Atom := Atom) C G
    · have hfix : π.1 a = a := hτC' a (Finset.mem_union_right _ haG)
      rw [hfix] at hbF
      exact Finset.disjoint_left.mp hsuppDisj hbF haG
    · have haA : a ∈ A := Finset.mem_sdiff.mpr ⟨ha, haG⟩
      exact Finset.disjoint_left.mp hτF (Finset.mem_image_of_mem (τ • ·) haA) hbF
  have hyF : π • x ∈ F.carrier := mem_of_freshOrbit_eq_of_disjoint hySharp hyDisj
  exact Set.disjoint_left.mp hdisjFG hyF hyG

/-- Maximum cardinality of relative least support over `C` among elements of a finite family `𝒲`.
-/
noncomputable def maxSuppOver (C : Finset Atom) (𝒲 : Finset (FSSet Atom X)) : ℕ :=
  𝒲.sup fun F => (suppOver (Atom := Atom) C F).card

omit [PermNominalSet Atom X] in
private theorem card_suppOver_le_maxSuppOver {C : Finset Atom} {𝒲 : Finset (FSSet Atom X)}
    {F : FSSet Atom X} (hF : F ∈ 𝒲) :
    (suppOver (Atom := Atom) C F).card ≤ maxSuppOver C 𝒲 :=
  Finset.le_sup (f := fun F : FSSet Atom X => (suppOver (Atom := Atom) C F).card) hF

omit [PermNominalSet Atom X] in
/-- Helper: a finite union of `FixingPerm Atom C`-invariant sets is `FixingPerm Atom C`-invariant.
-/
private theorem supports_empty_biUnion {C : Finset Atom} {𝒲 : Finset (FSSet Atom X)}
    (hzero : ∀ F ∈ 𝒲, suppOver (Atom := Atom) C F = ∅) :
    MulAction.Supports (FixingPerm Atom C) ((∅ : Finset Atom) : Set Atom)
      (⋃ F ∈ 𝒲, F.carrier) := by
  intro π _
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [Set.mem_iUnion, exists_prop]
  refine exists_congr fun F => and_congr_right fun hF => ?_
  have hfix : π⁻¹ • F = F := (suppOver_eq_empty_iff C F).mp (hzero F hF) π⁻¹
  have hmem : π.1⁻¹ • x ∈ (π⁻¹ • F).carrier ↔ x ∈ F.carrier := by
    change π.1⁻¹ • x ∈ π.1⁻¹ • F.carrier ↔ x ∈ F.carrier
    exact Set.smul_mem_smul_set_iff
  rw [hfix] at hmem
  exact hmem

/-- **Lemma 3** (Klin, Lasota, and Toruńczyk, FoSSaCS 2021): every split `(U, V)` of a
`FixingPerm Atom C`-orbit-finite family `ℱ` (with at most `l` orbits and dimension at most `d`)
witnessed by finite subfamilies `𝒰, 𝒱 ⊆ ℱ` with `dim_C(𝒰) + dim_C(𝒱) ≤ k` has a
`FixingPerm Atom C`-support of size at most `splitSupportBound k l d`. -/
theorem exists_support_of_isSplitOn :
    ∀ (k : ℕ) {C : Finset Atom} {D : Set X} {ℱ : Set (FSSet Atom X)} {l d : ℕ}
      {U V : Set X} {𝒰 𝒱 : Finset (FSSet Atom X)},
      (∀ π : FixingPerm Atom C, π.1 • D = D) →
      (∀ π : FixingPerm Atom C, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ) →
      (∀ F ∈ ℱ, F.carrier ⊆ D) →
      HasAtMostOrbits (FixingPerm Atom C) ℱ l →
      (∀ F ∈ ℱ, (suppOver (Atom := Atom) C F).card ≤ d) →
      U ∪ V = D → Disjoint U V →
      (↑𝒰 : Set (FSSet Atom X)) ⊆ ℱ → (⋃ F ∈ 𝒰, F.carrier) = U →
      (↑𝒱 : Set (FSSet Atom X)) ⊆ ℱ → (⋃ F ∈ 𝒱, F.carrier) = V →
      maxSuppOver C 𝒰 + maxSuppOver C 𝒱 ≤ k →
      ∃ S : Finset Atom, S.card ≤ splitSupportBound k l d ∧
        MulAction.Supports (FixingPerm Atom C) (S : Set Atom) U ∧
        MulAction.Supports (FixingPerm Atom C) (S : Set Atom) V := by
  classical
  intro k
  induction k with
  | zero =>
    intro C D ℱ l d U V 𝒰 𝒱 hD _ _ _ _ hUV hdisj _ hU _ _ hdim
    have hU0 : maxSuppOver C 𝒰 = 0 := Nat.eq_zero_of_add_eq_zero_right (Nat.le_zero.mp hdim)
    have hzero : ∀ F ∈ 𝒰, suppOver (Atom := Atom) C F = ∅ := fun F hF =>
      Finset.card_eq_zero.mp (Nat.le_zero.mp ((card_suppOver_le_maxSuppOver hF).trans hU0.le))
    have hsupU : MulAction.Supports (FixingPerm Atom C) ((∅ : Finset Atom) : Set Atom) U := by
      rw [← hU]
      exact supports_empty_biUnion hzero
    exact ⟨∅, le_rfl, hsupU, supports_compl_of_partition hD hUV hdisj hsupU⟩
  | succ k ih =>
    intro C D ℱ l d U V 𝒰 𝒱 hD hℱinv hℱsub hℱorb hℱdim hUV hdisj h𝒰sub hU h𝒱sub hV hdim
    -- First prove the special case `D = freshOrbit C F₀` for some `F₀ ∈ 𝒰' ∪ 𝒱'` (where empty
    -- sets have been removed).
    have hspecial :
        ∀ {D' : Set X} {ℱ' : Set (FSSet Atom X)} {U' V' : Set X}
          {𝒰' 𝒱' : Finset (FSSet Atom X)},
          (∀ π : FixingPerm Atom C, π.1 • D' = D') →
          (∀ π : FixingPerm Atom C, ∀ {F}, F ∈ ℱ' → π • F ∈ ℱ') →
          (∀ F ∈ ℱ', F.carrier ⊆ D') →
          HasAtMostOrbits (FixingPerm Atom C) ℱ' l →
          (∀ F ∈ ℱ', (suppOver (Atom := Atom) C F).card ≤ d) →
          U' ∪ V' = D' → Disjoint U' V' →
          (↑𝒰' : Set (FSSet Atom X)) ⊆ ℱ' → (⋃ F ∈ 𝒰', F.carrier) = U' →
          (↑𝒱' : Set (FSSet Atom X)) ⊆ ℱ' → (⋃ F ∈ 𝒱', F.carrier) = V' →
          maxSuppOver C 𝒰' + maxSuppOver C 𝒱' ≤ k + 1 →
          (∃ F₀ ∈ 𝒰' ∪ 𝒱', D' = freshOrbit C F₀) →
          ∃ S : Finset Atom, S.card ≤ d + splitSupportBound k (l * (d + 1) ^ d) d ∧
            MulAction.Supports (FixingPerm Atom C) (S : Set Atom) U' ∧
            MulAction.Supports (FixingPerm Atom C) (S : Set Atom) V' := by
      -- Prove the asymmetric special case `F₀ ∈ 𝒰'`, then deduce both sides by symmetry.
      have hspecial_left :
          ∀ {D' : Set X} {ℱ' : Set (FSSet Atom X)} {U' V' : Set X}
            {𝒰' 𝒱' : Finset (FSSet Atom X)},
            (∀ π : FixingPerm Atom C, π.1 • D' = D') →
            (∀ π : FixingPerm Atom C, ∀ {F}, F ∈ ℱ' → π • F ∈ ℱ') →
            (∀ F ∈ ℱ', F.carrier ⊆ D') →
            HasAtMostOrbits (FixingPerm Atom C) ℱ' l →
            (∀ F ∈ ℱ', (suppOver (Atom := Atom) C F).card ≤ d) →
            U' ∪ V' = D' → Disjoint U' V' →
            (↑𝒰' : Set (FSSet Atom X)) ⊆ ℱ' → (⋃ F ∈ 𝒰', F.carrier) = U' →
            (↑𝒱' : Set (FSSet Atom X)) ⊆ ℱ' → (⋃ F ∈ 𝒱', F.carrier) = V' →
            maxSuppOver C 𝒰' + maxSuppOver C 𝒱' ≤ k + 1 →
            (∃ F₀ ∈ 𝒰', D' = freshOrbit C F₀) →
            ∃ S : Finset Atom, S.card ≤ d + splitSupportBound k (l * (d + 1) ^ d) d ∧
              MulAction.Supports (FixingPerm Atom C) (S : Set Atom) U' ∧
              MulAction.Supports (FixingPerm Atom C) (S : Set Atom) V' := by
        intro D' ℱ' U' V' 𝒰' 𝒱' hD' hℱ'inv hℱ'sub hℱ'orb hℱ'dim hUV' hdisj'
          h𝒰'sub hU' h𝒱'sub hV' hdim' ⟨F₀, hF₀𝒰', hD'eq⟩
        let 𝒱ne : Finset (FSSet Atom X) := 𝒱'.filter fun G => G.carrier.Nonempty
        have h𝒱ne_sub : (↑𝒱ne : Set (FSSet Atom X)) ⊆ ℱ' := fun G hG =>
          h𝒱'sub (Finset.mem_filter.mp (Finset.mem_coe.mp hG)).1
        have h𝒱ne_union : (⋃ G ∈ 𝒱ne, G.carrier) = V' := by
          rw [← hV']
          apply Set.Subset.antisymm
          · exact Set.iUnion₂_subset fun G hG =>
              Set.subset_iUnion₂_of_subset G (Finset.mem_filter.mp hG).1 Set.Subset.rfl
          · refine Set.iUnion₂_subset fun G hG x hx => ?_
            exact Set.mem_iUnion₂.mpr ⟨G, Finset.mem_filter.mpr ⟨hG, ⟨x, hx⟩⟩, hx⟩
        by_cases h𝒱ne_empty : 𝒱ne = ∅
        · have hV'empty : V' = ∅ := by simp [← h𝒱ne_union, h𝒱ne_empty]
          have hsupV' :
              MulAction.Supports (FixingPerm Atom C) ((∅ : Finset Atom) : Set Atom) V' := by
            intro π _
            rw [hV'empty, Set.smul_set_empty]
          have hsupU' := supports_compl_of_partition hD' (Set.union_comm _ _ ▸ hUV')
            hdisj'.symm hsupV'
          exact ⟨∅, Nat.zero_le _, hsupU', hsupV'⟩
        · have hclaim3 : ∀ G ∈ 𝒱ne,
              ¬Disjoint (suppOver (Atom := Atom) C F₀) (suppOver (Atom := Atom) C G) := by
            intro G hG
            have hG𝒱' : G ∈ 𝒱' := (Finset.mem_filter.mp hG).1
            have hGne : G.carrier.Nonempty := (Finset.mem_filter.mp hG).2
            have hF₀U' : F₀.carrier ⊆ U' := by
              rw [← hU']
              exact Set.subset_iUnion₂_of_subset F₀ hF₀𝒰' Set.Subset.rfl
            have hGV' : G.carrier ⊆ V' := by
              rw [← hV']
              exact Set.subset_iUnion₂_of_subset G hG𝒱' Set.Subset.rfl
            exact not_disjoint_suppOver_of_disjoint_carrier
              (hD'eq ▸ hℱ'sub G (h𝒱'sub hG𝒱'))
              (Disjoint.mono hF₀U' hGV' hdisj') hGne
          let T : Finset Atom := suppOver (Atom := Atom) C F₀
          have hTcard : T.card ≤ d := hℱ'dim F₀ (h𝒰'sub hF₀𝒰')
          let C' : Finset Atom := C ∪ T
          have hsubC : ∀ π : FixingPerm Atom C',
              π.1 ∈ fixingSubgroup (Equiv.Perm Atom) (C : Set Atom) := fun π =>
            mem_fixingPerm_iff.mpr fun c hc =>
              fixingPerm_apply_of_mem π (Finset.mem_union_left _ hc)
          let lift : FixingPerm Atom C' → FixingPerm Atom C := fun π => ⟨π.1, hsubC π⟩
          have hD'C' : ∀ π : FixingPerm Atom C', π.1 • D' = D' := fun π => hD' (lift π)
          have hℱ'invC' : ∀ π : FixingPerm Atom C', ∀ {F}, F ∈ ℱ' → π • F ∈ ℱ' :=
            fun π _ hF => hℱ'inv (lift π) hF
          have hℱ'orbC' : HasAtMostOrbits (FixingPerm Atom C') ℱ' (l * (d + 1) ^ d) :=
            (hasAtMostOrbits_add_constants T hℱ'inv hℱ'orb hℱ'dim).mono
              (Nat.mul_le_mul_left l (Nat.pow_le_pow_left (Nat.succ_le_succ hTcard) d))
          have hℱ'dimC' : ∀ F ∈ ℱ', (suppOver (Atom := Atom) C' F).card ≤ d := by
            intro F hF
            rw [suppOver_union]
            exact (Finset.card_le_card Finset.sdiff_subset).trans (hℱ'dim F hF)
          have hdim𝒰' : maxSuppOver C' 𝒰' ≤ maxSuppOver C 𝒰' := by
            refine Finset.sup_le fun F hF => ?_
            rw [suppOver_union]
            exact (Finset.card_le_card Finset.sdiff_subset).trans (card_suppOver_le_maxSuppOver hF)
          have hdim𝒱' : maxSuppOver C' 𝒱ne + 1 ≤ maxSuppOver C 𝒱' := by
            obtain ⟨G₁, hG₁⟩ := Finset.nonempty_iff_ne_empty.mpr h𝒱ne_empty
            have hlt : ∀ G ∈ 𝒱ne, (suppOver (Atom := Atom) C' G).card + 1 ≤
                (suppOver (Atom := Atom) C G).card := by
              intro G hG
              rw [suppOver_union]
              have hnotdisj := hclaim3 G hG
              rw [Finset.not_disjoint_iff] at hnotdisj
              obtain ⟨a, haT, haG⟩ := hnotdisj
              have hssub : suppOver (Atom := Atom) C G \ T ⊂ suppOver (Atom := Atom) C G :=
                Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq =>
                  (Finset.mem_sdiff.mp (hEq.symm ▸ haG)).2 haT⟩
              exact Finset.card_lt_card hssub
            have hle : maxSuppOver C' 𝒱ne + 1 ≤ maxSuppOver C 𝒱ne := by
              by_cases h0 : maxSuppOver C' 𝒱ne = 0
              · rw [h0, zero_add]
                exact (Nat.succ_le_succ (Nat.zero_le _)).trans
                  ((hlt G₁ hG₁).trans (card_suppOver_le_maxSuppOver hG₁))
              · obtain ⟨G, hG, hGeq⟩ := Finset.exists_mem_eq_sup 𝒱ne
                  (Finset.nonempty_iff_ne_empty.mpr h𝒱ne_empty)
                  (fun F : FSSet Atom X => (suppOver (Atom := Atom) C' F).card)
                change maxSuppOver C' 𝒱ne = (suppOver (Atom := Atom) C' G).card at hGeq
                rw [hGeq]
                exact (hlt G hG).trans (card_suppOver_le_maxSuppOver hG)
            have hmono : maxSuppOver C 𝒱ne ≤ maxSuppOver C 𝒱' :=
              Finset.sup_mono (Finset.filter_subset _ _)
            exact hle.trans hmono
          have hdimC' : maxSuppOver C' 𝒰' + maxSuppOver C' 𝒱ne ≤ k := by omega
          obtain ⟨T', hT'card, hT'U', hT'V'⟩ := ih hD'C' hℱ'invC' hℱ'sub hℱ'orbC' hℱ'dimC'
            hUV' hdisj' h𝒰'sub hU' h𝒱ne_sub h𝒱ne_union hdimC'
          refine ⟨T ∪ T', (Finset.card_union_le T T').trans (Nat.add_le_add hTcard hT'card), ?_, ?_⟩
          · intro π hπ
            have hπC' : π.1 ∈ fixingSubgroup (Equiv.Perm Atom) (C' : Set Atom) :=
              mem_fixingPerm_iff.mpr fun c hc => by
                rcases Finset.mem_union.mp hc with hcC | hcT
                · exact fixingPerm_apply_of_mem π hcC
                · exact hπ (Finset.mem_coe.mpr (Finset.mem_union_left _ hcT))
            exact hT'U' ⟨π.1, hπC'⟩ fun {a} ha =>
              hπ (Finset.mem_coe.mpr (Finset.mem_union_right _ ha))
          · intro π hπ
            have hπC' : π.1 ∈ fixingSubgroup (Equiv.Perm Atom) (C' : Set Atom) :=
              mem_fixingPerm_iff.mpr fun c hc => by
                rcases Finset.mem_union.mp hc with hcC | hcT
                · exact fixingPerm_apply_of_mem π hcC
                · exact hπ (Finset.mem_coe.mpr (Finset.mem_union_left _ hcT))
            exact hT'V' ⟨π.1, hπC'⟩ fun {a} ha =>
              hπ (Finset.mem_coe.mpr (Finset.mem_union_right _ ha))
      intro D' ℱ' U' V' 𝒰' 𝒱' hD' hℱ'inv hℱ'sub hℱ'orb hℱ'dim hUV' hdisj'
        h𝒰'sub hU' h𝒱'sub hV' hdim' ⟨F₀, hF₀, hD'eq⟩
      rcases Finset.mem_union.mp hF₀ with hF₀𝒰' | hF₀𝒱'
      · exact hspecial_left hD' hℱ'inv hℱ'sub hℱ'orb hℱ'dim hUV' hdisj'
          h𝒰'sub hU' h𝒱'sub hV' hdim' ⟨F₀, hF₀𝒰', hD'eq⟩
      · obtain ⟨S, hScard, hSV', hSU'⟩ := hspecial_left hD' hℱ'inv hℱ'sub hℱ'orb hℱ'dim
          (Set.union_comm _ _ ▸ hUV') hdisj'.symm h𝒱'sub hV' h𝒰'sub hU'
          (Nat.add_comm _ _ ▸ hdim') ⟨F₀, hF₀𝒱', hD'eq⟩
        exact ⟨S, hScard, hSU', hSV'⟩
    -- General case: pick one rep per `FixingPerm Atom C`-orbit of `ℱ` meeting `𝒰 ∪ 𝒱`.
    obtain ⟨reps, hreps_card, hreps_sub, hreps_cov⟩ := hℱorb
    have hℱorb : HasAtMostOrbits (FixingPerm Atom C) ℱ l :=
      ⟨reps, hreps_card, hreps_sub, hreps_cov⟩
    let hit : Finset (FSSet Atom X) :=
      reps.filter fun r => ∃ F ∈ 𝒰 ∪ 𝒱, F ∈ MulAction.orbit (FixingPerm Atom C) r
    have hchoose : ∀ r ∈ hit, ∃ F ∈ 𝒰 ∪ 𝒱, F ∈ MulAction.orbit (FixingPerm Atom C) r :=
      fun r hr => (Finset.mem_filter.mp hr).2
    choose repF hrepF_mem hrepF_orb using hchoose
    -- Apply `hspecial` on `F♯` for each chosen orbit representative `F`.
    have hper : ∀ (r : FSSet Atom X) (hr : r ∈ hit),
        ∃ S : Finset Atom, S.card ≤ d + splitSupportBound k (l * (d + 1) ^ d) d ∧
          MulAction.Supports (FixingPerm Atom C) (S : Set Atom)
            (U ∩ freshOrbit C (repF r hr)) := by
      intro r hr
      let F₀ := repF r hr
      let D' := freshOrbit C F₀
      have hD' : ∀ π : FixingPerm Atom C, π.1 • D' = D' := freshOrbit_invariant C F₀
      let restrictF : FSSet Atom X → FSSet Atom X := fun G => G.interInvariant C D' hD'
      have hrestrict_eqv : ∀ (π : FixingPerm Atom C) (G : FSSet Atom X),
          restrictF (π • G) = π • restrictF G := FSSet.interInvariant_smul C D' hD'
      let ℱ' : Set (FSSet Atom X) := restrictF '' ℱ
      have hℱ'inv : ∀ π : FixingPerm Atom C, ∀ {G}, G ∈ ℱ' → π • G ∈ ℱ' := by
        rintro π _ ⟨G, hG, rfl⟩
        exact ⟨π • G, hℱinv π hG, hrestrict_eqv π G⟩
      have hℱ'sub : ∀ G ∈ ℱ', G.carrier ⊆ D' := by
        rintro _ ⟨G, -, rfl⟩
        exact Set.inter_subset_right
      have hℱ'orb : HasAtMostOrbits (FixingPerm Atom C) ℱ' l :=
        hℱorb.image hrestrict_eqv
      have hℱ'dim : ∀ G ∈ ℱ', (suppOver (Atom := Atom) C G).card ≤ d := by
        rintro _ ⟨G, hG, rfl⟩
        exact (Finset.card_le_card (FSSet.suppOver_interInvariant_subset C D' hD' G)).trans
          (hℱdim G hG)
      let 𝒰' : Finset (FSSet Atom X) := 𝒰.image restrictF
      let 𝒱' : Finset (FSSet Atom X) := 𝒱.image restrictF
      have h𝒰'sub : (↑𝒰' : Set (FSSet Atom X)) ⊆ ℱ' := by
        intro G hG
        obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hG)
        exact ⟨H, h𝒰sub hH, rfl⟩
      have h𝒱'sub : (↑𝒱' : Set (FSSet Atom X)) ⊆ ℱ' := by
        intro G hG
        obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hG)
        exact ⟨H, h𝒱sub hH, rfl⟩
      have hU' : (⋃ G ∈ 𝒰', G.carrier) = U ∩ D' := by
        rw [← hU]
        ext x
        simp only [𝒰', Set.mem_iUnion, Finset.mem_image, Set.mem_inter_iff, exists_prop]
        constructor
        · rintro ⟨_, ⟨H, hH, rfl⟩, hxH, hxD'⟩
          exact ⟨⟨H, hH, hxH⟩, hxD'⟩
        · rintro ⟨⟨H, hH, hxH⟩, hxD'⟩
          exact ⟨restrictF H, ⟨H, hH, rfl⟩, hxH, hxD'⟩
      have hV' : (⋃ G ∈ 𝒱', G.carrier) = V ∩ D' := by
        rw [← hV]
        ext x
        simp only [𝒱', Set.mem_iUnion, Finset.mem_image, Set.mem_inter_iff, exists_prop]
        constructor
        · rintro ⟨_, ⟨H, hH, rfl⟩, hxH, hxD'⟩
          exact ⟨⟨H, hH, hxH⟩, hxD'⟩
        · rintro ⟨⟨H, hH, hxH⟩, hxD'⟩
          exact ⟨restrictF H, ⟨H, hH, rfl⟩, hxH, hxD'⟩
      have hUV' : (U ∩ D') ∪ (V ∩ D') = D' := by
        rw [← Set.union_inter_distrib_right, hUV]
        have hF₀ℱ : F₀ ∈ ℱ := by
          rcases Finset.mem_union.mp (hrepF_mem r hr) with h | h
          · exact h𝒰sub h
          · exact h𝒱sub h
        exact Set.inter_eq_right.mpr (freshOrbit_subset hD (hℱsub F₀ hF₀ℱ))
      have hdisj' : Disjoint (U ∩ D') (V ∩ D') :=
        Disjoint.mono Set.inter_subset_left Set.inter_subset_left hdisj
      have hdim𝒰' : maxSuppOver C 𝒰' ≤ maxSuppOver C 𝒰 := by
        refine Finset.sup_le fun G hG => ?_
        obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hG
        exact (Finset.card_le_card (FSSet.suppOver_interInvariant_subset C D' hD' H)).trans
          (card_suppOver_le_maxSuppOver hH)
      have hdim𝒱' : maxSuppOver C 𝒱' ≤ maxSuppOver C 𝒱 := by
        refine Finset.sup_le fun G hG => ?_
        obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hG
        exact (Finset.card_le_card (FSSet.suppOver_interInvariant_subset C D' hD' H)).trans
          (card_suppOver_le_maxSuppOver hH)
      have hmem' : restrictF F₀ ∈ 𝒰' ∪ 𝒱' := by
        rcases Finset.mem_union.mp (hrepF_mem r hr) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem restrictF h)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem restrictF h)
      obtain ⟨S, hScard, hSU', -⟩ := hspecial hD' hℱ'inv hℱ'sub hℱ'orb hℱ'dim
        hUV' hdisj' h𝒰'sub hU' h𝒱'sub hV' (Nat.add_le_add hdim𝒰' hdim𝒱' |>.trans hdim)
        ⟨restrictF F₀, hmem', (freshOrbit_inter_self C F₀).symm⟩
      exact ⟨S, hScard, hSU'⟩
    choose SF hSFcard hSFsup using hper
    let S : Finset Atom := hit.attach.biUnion fun r => SF r.1 r.2
    -- Prove that `D = ⋃ r ∈ hit, (repF r)♯` using Claim 1 and orbit invariance of `F♯`.
    have hcoverD : (⋃ r ∈ hit.attach, freshOrbit C (repF r.1 r.2)) = D := by
      have hclaim1 : (⋃ F ∈ 𝒰 ∪ 𝒱, freshOrbit C F) = D := by
        apply cover_by_freshOrbit hD
        · intro x hxD
          rw [← hUV] at hxD
          rcases hxD with hxU | hxV
          · rw [← hU] at hxU
            obtain ⟨F, hF, hxF⟩ := Set.mem_iUnion₂.mp hxU
            exact ⟨F, Finset.mem_union_left _ hF, hxF⟩
          · rw [← hV] at hxV
            obtain ⟨F, hF, hxF⟩ := Set.mem_iUnion₂.mp hxV
            exact ⟨F, Finset.mem_union_right _ hF, hxF⟩
        · intro F hF
          rcases Finset.mem_union.mp hF with h | h
          · exact hℱsub F (h𝒰sub h)
          · exact hℱsub F (h𝒱sub h)
      rw [← hclaim1]
      apply Set.Subset.antisymm
      · refine Set.iUnion₂_subset fun r _ =>
          Set.subset_iUnion₂_of_subset (repF r.1 r.2) (hrepF_mem r.1 r.2) Set.Subset.rfl
      · refine Set.iUnion₂_subset fun F hF => ?_
        have hFℱ : F ∈ ℱ := by
          rcases Finset.mem_union.mp hF with h | h
          · exact h𝒰sub h
          · exact h𝒱sub h
        obtain ⟨r, hr, hFr⟩ := hreps_cov F hFℱ
        have hrhit : r ∈ hit := Finset.mem_filter.mpr ⟨hr, F, hF, hFr⟩
        have hsame : freshOrbit C F = freshOrbit C (repF r hrhit) := by
          obtain ⟨π₁, hπ₁⟩ := hFr
          obtain ⟨π₂, hπ₂⟩ := hrepF_orb r hrhit
          dsimp only at hπ₁ hπ₂
          rw [← hπ₁, ← hπ₂, freshOrbit_smul, freshOrbit_smul]
        rw [hsame]
        exact Set.subset_iUnion₂_of_subset ⟨r, hrhit⟩ (Finset.mem_attach _ _) Set.Subset.rfl
    have hsupU : MulAction.Supports (FixingPerm Atom C) (S : Set Atom) U := by
      intro π hπ
      have hUeq : U = ⋃ r ∈ hit.attach, U ∩ freshOrbit C (repF r.1 r.2) := by
        have hUD : U ⊆ D := hUV ▸ Set.subset_union_left
        calc U = U ∩ D := (Set.inter_eq_left.mpr hUD).symm
          _ = U ∩ ⋃ r ∈ hit.attach, freshOrbit C (repF r.1 r.2) := by rw [hcoverD]
          _ = ⋃ r ∈ hit.attach, U ∩ freshOrbit C (repF r.1 r.2) := Set.inter_iUnion₂ _ _
      change π.1 • U = U
      rw [hUeq, smul_set_biUnion]
      refine Set.iUnion₂_congr fun r _ => ?_
      apply hSFsup r.1 r.2 π
      intro a ha
      exact hπ (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨r, Finset.mem_attach _ _, ha⟩))
    refine ⟨S, ?_, hsupU, supports_compl_of_partition hD hUV hdisj hsupU⟩
    calc S.card ≤ ∑ r ∈ hit.attach, (SF r.1 r.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ hit.attach, (d + splitSupportBound k (l * (d + 1) ^ d) d) :=
          Finset.sum_le_sum fun r _ => hSFcard r.1 r.2
      _ = hit.card * (d + splitSupportBound k (l * (d + 1) ^ d) d) := by simp
      _ ≤ reps.card * (d + splitSupportBound k (l * (d + 1) ^ d) d) :=
          Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ ≤ l * (d + splitSupportBound k (l * (d + 1) ^ d) d) :=
          Nat.mul_le_mul_right _ hreps_card

/-- **Lemma 1 (support bound)** of Klin, Lasota, and Toruńczyk (FoSSaCS 2021): every split of an
equivariant, orbit-finite family `ℱ` (with at most `l` orbits and dimension at most `d`) has a
finite support of size at most `splitSupportBound (2 * d) l d`. -/
theorem splits_support_card_le {ℱ : Set (FSSet Atom X)} {l d : ℕ}
    (hℱinv : ∀ π : Equiv.Perm Atom, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ)
    (hℱorb : HasAtMostOrbits (Equiv.Perm Atom) ℱ l)
    (hℱdim : ∀ F ∈ ℱ, (permSupp (Atom := Atom) F).card ≤ d)
    {U V : Set X} (hsplit : IsSplit (FSSet.carrier '' ℱ) U V) :
    ∃ S : Finset Atom, S.card ≤ splitSupportBound (2 * d) l d ∧
      MulAction.Supports (Equiv.Perm Atom) (S : Set Atom) U ∧
      MulAction.Supports (Equiv.Perm Atom) (S : Set Atom) V := by
  classical
  obtain ⟨hUV, hdisj, ⟨𝒰₀, h𝒰₀sub, h𝒰₀eq⟩, ⟨𝒱₀, h𝒱₀sub, h𝒱₀eq⟩⟩ := hsplit
  have hliftU : ∀ G ∈ 𝒰₀, ∃ F ∈ ℱ, F.carrier = G := fun G hG => h𝒰₀sub hG
  have hliftV : ∀ G ∈ 𝒱₀, ∃ F ∈ ℱ, F.carrier = G := fun G hG => h𝒱₀sub hG
  choose liftU hliftU_mem hliftU_eq using hliftU
  choose liftV hliftV_mem hliftV_eq using hliftV
  let 𝒰 : Finset (FSSet Atom X) := 𝒰₀.attach.image fun G => liftU G.1 G.2
  let 𝒱 : Finset (FSSet Atom X) := 𝒱₀.attach.image fun G => liftV G.1 G.2
  have h𝒰sub : (↑𝒰 : Set (FSSet Atom X)) ⊆ ℱ := by
    intro F hF
    obtain ⟨⟨G, hG⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
    exact hliftU_mem G hG
  have h𝒱sub : (↑𝒱 : Set (FSSet Atom X)) ⊆ ℱ := by
    intro F hF
    obtain ⟨⟨G, hG⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
    exact hliftV_mem G hG
  have h𝒰eq : (⋃ F ∈ 𝒰, F.carrier) = U := by
    rw [← h𝒰₀eq]
    ext x
    simp only [𝒰, Set.mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and, exists_prop]
    constructor
    · rintro ⟨_, ⟨⟨G, hG⟩, rfl⟩, hx⟩
      rw [hliftU_eq G hG] at hx
      exact ⟨G, hG, hx⟩
    · rintro ⟨G, hG, hx⟩
      exact ⟨liftU G hG, ⟨⟨G, hG⟩, rfl⟩, (hliftU_eq G hG).symm ▸ hx⟩
  have h𝒱eq : (⋃ F ∈ 𝒱, F.carrier) = V := by
    rw [← h𝒱₀eq]
    ext x
    simp only [𝒱, Set.mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and, exists_prop]
    constructor
    · rintro ⟨_, ⟨⟨G, hG⟩, rfl⟩, hx⟩
      rw [hliftV_eq G hG] at hx
      exact ⟨G, hG, hx⟩
    · rintro ⟨G, hG, hx⟩
      exact ⟨liftV G hG, ⟨⟨G, hG⟩, rfl⟩, (hliftV_eq G hG).symm ▸ hx⟩
  have hℱorb0 : HasAtMostOrbits (FixingPerm Atom (∅ : Finset Atom)) ℱ l := by
    obtain ⟨reps, hcard, hsub, hcov⟩ := hℱorb
    refine ⟨reps, hcard, hsub, fun F hF => ?_⟩
    obtain ⟨r, hr, π, rfl⟩ := hcov F hF
    exact ⟨r, hr, ⟨π, by simp⟩, rfl⟩
  have hℱdim0 : ∀ F ∈ ℱ, (suppOver (Atom := Atom) ∅ F).card ≤ d := fun F hF => by
    simpa using hℱdim F hF
  have hdim𝒰 : maxSuppOver (∅ : Finset Atom) 𝒰 ≤ d :=
    Finset.sup_le fun F hF => hℱdim0 F (h𝒰sub hF)
  have hdim𝒱 : maxSuppOver (∅ : Finset Atom) 𝒱 ≤ d :=
    Finset.sup_le fun F hF => hℱdim0 F (h𝒱sub hF)
  obtain ⟨S, hScard, hSU, hSV⟩ := exists_support_of_isSplitOn (C := ∅) (D := Set.univ) (2 * d)
    (fun _ => Set.smul_set_univ) (fun π _ hF => hℱinv π.1 hF)
    (fun _ _ => Set.subset_univ _) hℱorb0 hℱdim0 hUV hdisj h𝒰sub h𝒰eq h𝒱sub h𝒱eq (by omega)
  refine ⟨S, hScard, ?_, ?_⟩
  · intro π hπ
    exact hSU ⟨π, by simp⟩ hπ
  · intro π hπ
    exact hSV ⟨π, by simp⟩ hπ

/-- **Lemma 1 (orbit bound)** of Klin, Lasota, and Toruńczyk (FoSSaCS 2021): the set of splits of
an equivariant, orbit-finite family `ℱ` (with at most `l` orbits and dimension at most `d`) has at
most `splitOrbitBound l d` orbits under `Equiv.Perm Atom`. -/
theorem hasAtMostOrbits_splits {ℱ : Set (FSSet Atom X)} {l d : ℕ}
    (hℱinv : ∀ π : Equiv.Perm Atom, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ)
    (hℱorb : HasAtMostOrbits (Equiv.Perm Atom) ℱ l)
    (hℱdim : ∀ F ∈ ℱ, (permSupp (Atom := Atom) F).card ≤ d) :
    HasAtMostOrbits (Equiv.Perm Atom)
      {p : Set X × Set X | IsSplit (FSSet.carrier '' ℱ) p.1 p.2} (splitOrbitBound l d) := by
  classical
  let N : ℕ := splitSupportBound (2 * d) l d
  obtain ⟨S₀, -, hS₀card⟩ := (Set.infinite_univ (α := Atom)).exists_subset_card_eq N
  -- Apply Lemma 2 to bound the `FixingPerm Atom S₀`-orbits of `ℱ`.
  have hℱorb0 : HasAtMostOrbits (FixingPerm Atom (∅ : Finset Atom)) ℱ l := by
    obtain ⟨reps, hcard, hsub, hcov⟩ := hℱorb
    refine ⟨reps, hcard, hsub, fun F hF => ?_⟩
    obtain ⟨r, hr, π, rfl⟩ := hcov F hF
    exact ⟨r, hr, ⟨π, by simp⟩, rfl⟩
  have hℱorbS₀ : HasAtMostOrbits (FixingPerm Atom S₀) ℱ (l * (N + 1) ^ d) := by
    have h := hasAtMostOrbits_add_constants (C := (∅ : Finset Atom)) S₀
      (fun π _ hF => hℱinv π.1 hF) hℱorb0 (fun F hF => by simpa using hℱdim F hF)
    rw [Finset.empty_union, hS₀card] at h
    exact h
  obtain ⟨oreps, horeps_card, horeps_sub, horeps_cov⟩ := hℱorbS₀
  -- Every split supported by `S₀` is uniquely determined by which orbit reps lie inside `U`.
  let G : Set (Set X × Set X) := {p | IsSplit (FSSet.carrier '' ℱ) p.1 p.2}
  have hG_inv : ∀ (π : Equiv.Perm Atom) {p : Set X × Set X}, p ∈ G → π • p ∈ G :=
    fun π _ hp => isSplit_smul hℱinv π hp
  let sig : Set X × Set X → Finset (FSSet Atom X) :=
    fun p => oreps.filter fun F => F.carrier ⊆ p.1
  let validSigs : Finset (Finset (FSSet Atom X)) :=
    oreps.powerset.filter fun B =>
      ∃ p ∈ G, MulAction.Supports (Equiv.Perm Atom) (S₀ : Set Atom) p.1 ∧ sig p = B
  have hchoose : ∀ B ∈ validSigs,
      ∃ p ∈ G, MulAction.Supports (Equiv.Perm Atom) (S₀ : Set Atom) p.1 ∧ sig p = B :=
    fun B hB => (Finset.mem_filter.mp hB).2
  choose repP hrepP_mem hrepP_sup hrepP_sig using hchoose
  -- Uniqueness: two splits supported by `S₀` with the same signature are equal.
  have hsig_inj : ∀ {p₁ p₂ : Set X × Set X}, p₁ ∈ G → p₂ ∈ G →
      MulAction.Supports (Equiv.Perm Atom) (S₀ : Set Atom) p₁.1 →
      MulAction.Supports (Equiv.Perm Atom) (S₀ : Set Atom) p₂.1 →
      sig p₁ = sig p₂ → p₁ = p₂ := by
    have hreconstruct : ∀ {p : Set X × Set X}, p ∈ G →
        MulAction.Supports (Equiv.Perm Atom) (S₀ : Set Atom) p.1 →
        p.1 = ⋃ F ∈ sig p, ⋃ π : FixingPerm Atom S₀, π.1 • F.carrier := by
      intro p hp hsup
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨-, -, ⟨𝒰, h𝒰sub, h𝒰eq⟩, -⟩ := hp
        rw [← h𝒰eq] at hx
        obtain ⟨K, hK𝒰, hxK⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨F, hFℱ, rfl⟩ := h𝒰sub hK𝒰
        obtain ⟨r, hr, π, rfl⟩ := horeps_cov F hFℱ
        have hFsub : (π • r).carrier ⊆ p.1 := by
          rw [← h𝒰eq]
          exact Set.subset_iUnion₂_of_subset (π • r).carrier hK𝒰 Set.Subset.rfl
        have hrsub : r.carrier ⊆ p.1 := by
          intro y hy
          have hmem : π.1 • y ∈ p.1 := hFsub (Set.smul_mem_smul_set hy)
          have hfix : π.1 • p.1 = p.1 := hsup π.1 fun {a} ha => fixingPerm_apply_of_mem π ha
          rw [← hfix] at hmem
          exact Set.smul_mem_smul_set_iff.mp hmem
        refine Set.mem_iUnion₂.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hrsub⟩, ?_⟩
        exact Set.mem_iUnion.mpr ⟨π, hxK⟩
      · refine Set.iUnion₂_subset fun r hr => Set.iUnion_subset fun π => ?_
        have hrsub : r.carrier ⊆ p.1 := (Finset.mem_filter.mp hr).2
        have hfix : π.1 • p.1 = p.1 := hsup π.1 fun {a} ha => fixingPerm_apply_of_mem π ha
        rw [← hfix]
        exact Set.smul_set_mono hrsub
    intro p₁ p₂ hp₁ hp₂ hsup₁ hsup₂ hsig
    have h1 : p₁.1 = p₂.1 := by
      rw [hreconstruct hp₁ hsup₁, hreconstruct hp₂ hsup₂, hsig]
    have h2 : p₁.2 = p₂.2 := by
      rw [eq_compl_of_partition hp₁.1 hp₁.2.1, eq_compl_of_partition hp₂.1 hp₂.2.1, h1]
    exact Prod.ext h1 h2
  refine ⟨validSigs.attach.image fun B => repP B.1 B.2, ?_, ?_, ?_⟩
  · calc (validSigs.attach.image fun B => repP B.1 B.2).card
        ≤ validSigs.attach.card := Finset.card_image_le
      _ = validSigs.card := Finset.card_attach
      _ ≤ oreps.powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ oreps.card := Finset.card_powerset _
      _ ≤ 2 ^ (l * (N + 1) ^ d) := Nat.pow_le_pow_right (by decide) horeps_card
  · intro p hp
    obtain ⟨⟨B, hB⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact hrepP_mem B hB
  · intro p hp
    obtain ⟨S, hScard, hSU, -⟩ := splits_support_card_le hℱinv hℱorb hℱdim hp
    have hSle : S.card ≤ S₀.card := hScard.trans_eq hS₀card.symm
    obtain ⟨S₁, hS₁sub, hS₁card⟩ := Finset.exists_subset_card_eq hSle
    obtain ⟨e⟩ := (⟨Fintype.equivOfCardEq (by simp [hS₁card])⟩ : Nonempty (↥S ≃ ↥S₁))
    let f : Atom → Atom := fun a => if ha : a ∈ S then (e ⟨a, ha⟩).1 else a
    have hf_inj : Set.InjOn f (S : Set Atom) := by
      intro a₁ ha₁ a₂ ha₂ hEq
      have ha₁' : a₁ ∈ S := ha₁
      have ha₂' : a₂ ∈ S := ha₂
      simp only [f, ha₁', ha₂', ↓reduceDIte] at hEq
      exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
    obtain ⟨π, -, hπS⟩ := exists_finPerm_fixing_of_injOn (C := ∅) (A := S)
      (Finset.disjoint_empty_right S) hf_inj (fun _ _ => Finset.notMem_empty _)
    have hπp_mem : π.1 • p ∈ G := hG_inv π.1 hp
    have hπp_sup : MulAction.Supports (Equiv.Perm Atom) (S₀ : Set Atom) (π.1 • p).1 := by
      have hsupImg := supports_image_perm hSU π.1
      refine hsupImg.mono ?_
      intro b hb
      obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      have hval : π.1 a = f a := hπS a haS
      rw [hval]
      simp only [f, haS, ↓reduceDIte]
      exact hS₁sub (e ⟨a, haS⟩).2
    have hBmem : sig (π.1 • p) ∈ validSigs := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), π.1 • p, hπp_mem, hπp_sup, rfl⟩
    refine ⟨repP (sig (π.1 • p)) hBmem,
      Finset.mem_image.mpr ⟨⟨sig (π.1 • p), hBmem⟩, Finset.mem_attach _ _, rfl⟩, π.1⁻¹, ?_⟩
    have hEq : repP (sig (π.1 • p)) hBmem = π.1 • p :=
      hsig_inj (hrepP_mem _ hBmem) hπp_mem (hrepP_sup _ hBmem) hπp_sup (hrepP_sig _ hBmem)
    change π.1⁻¹ • repP (sig (π.1 • p)) hBmem = p
    rw [hEq, inv_smul_smul]

/-- **Lemma 1** of Klin, Lasota, and Toruńczyk (FoSSaCS 2021), phrased directly with
`Cslib.Nominal.OrbitFinite`: the set of splits of an equivariant, orbit-finite family of finitely
supported subsets over equality atoms is orbit-finite. -/
theorem orbitFinite_splits {ℱ : Set (FSSet Atom X)} {l d : ℕ}
    (hℱinv : ∀ π : Equiv.Perm Atom, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ)
    (hℱorb : HasAtMostOrbits (Equiv.Perm Atom) ℱ l)
    (hℱdim : ∀ F ∈ ℱ, (permSupp (Atom := Atom) F).card ≤ d) :
    OrbitFinite (Equiv.Perm Atom) Atom
      {p : Set X × Set X | IsSplit (FSSet.carrier '' ℱ) p.1 p.2} := by
  have hEqv : ∀ π : Equiv.Perm Atom,
      π • {p : Set X × Set X | IsSplit (FSSet.carrier '' ℱ) p.1 p.2} =
        {p : Set X × Set X | IsSplit (FSSet.carrier '' ℱ) p.1 p.2} := by
    intro π
    ext p
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact ⟨fun h => by simpa [smul_inv_smul] using isSplit_smul hℱinv π h,
      fun h => isSplit_smul hℱinv π⁻¹ h⟩
  exact (orbitFinite_iff_exists_hasAtMostOrbits hEqv).mpr
    ⟨splitOrbitBound l d, hasAtMostOrbits_splits hℱinv hℱorb hℱdim⟩

end Splits

end Cslib.Nominal
