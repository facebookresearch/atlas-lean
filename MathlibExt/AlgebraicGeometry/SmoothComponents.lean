/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.RegularLocalRing.Smooth
public import MathlibExt.RingTheory.RegularLocalRing.IsDomain
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober

/-!
# Irreducible components of smooth schemes over a regular base

* `AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth` and
  `AlgebraicGeometry.isDomain_stalk_of_smooth`: for a smooth morphism `X ⟶ Spec R` with `R` a
  regular ring (for instance a field), the stalks of `X` are regular local rings, hence domains;
* `AlgebraicGeometry.isIrreducible_setOf_specializes`: the generizations of a point whose stalk is a
  domain form an irreducible set;
* `AlgebraicGeometry.eq_closure_setOf_specializes` and
  `AlgebraicGeometry.disjoint_of_mem_irreducibleComponents`: if every stalk of `X` is a domain, the
  only irreducible component of `X` through a point is the closure of its generizations, so distinct
  irreducible components are disjoint;
* `AlgebraicGeometry.isClopen_of_mem_irreducibleComponents` and
  `AlgebraicGeometry.connectedComponent_eq_irreducibleComponent`: if moreover `X` is locally
  noetherian, its irreducible components are open and closed, and they are its connected
  components;
* `AlgebraicGeometry.isClopen_of_mem_irreducibleComponents_of_smooth` and
  `AlgebraicGeometry.connectedComponent_eq_irreducibleComponent_of_smooth`: so for a scheme smooth
  over a regular ring, in particular over a field, the irreducible components are open and are the
  connected components.

For the openness, an affine open neighbourhood `U` of a point of a component `Z` is a noetherian
space, so it has finitely many irreducible components; the closures in `X` of those that miss `Z`
form a closed set covering `U \ Z`, because every point of `U` lies in a component of `U` whose
closure lies in the unique component of `X` through that point.

References: the Stacks project, Commutative Algebra, Lemma 10.163.10 (Tag 07NF), for the
regularity of smooth algebras over regular rings, and Properties, Lemma 28.5.7, for the finiteness
of the set of irreducible components of a noetherian scheme. The planned page states the
conclusion through normality (Properties, Lemma 28.7.7, Tag 033N); the argument here uses only
that the local rings are domains.
-/

@[expose] public section

open CategoryTheory Topology TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- **Stalks of smooth schemes over a regular ring are regular.** If `X ⟶ Spec R` is smooth and `R`
is a regular ring, then every stalk of `X` is a regular local ring. -/
theorem isRegularLocalRing_stalk_of_smooth {R : CommRingCat.{u}} [IsRegularRing R]
    (f : X ⟶ Spec R) [Smooth f] (x : X) : IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU : IsAffineOpen U := hU
  have : IsRegularRing Γ(X, U) := by
    have hsm := f.smooth_appLE (isAffineOpen_top (Spec R)) hU le_top
    have : IsRegularRing Γ(Spec R, ⊤) :=
      IsRegularRing.of_ringEquiv (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
    let _ := (f.appLE ⊤ U le_top).hom.toAlgebra
    have : Algebra.Smooth Γ(Spec R, ⊤) Γ(X, U) := hsm
    exact IsRegularRing.of_smooth (R := Γ(Spec R, ⊤))
  let x' : U := ⟨x, hxU⟩
  let _ := X.presheaf.algebra_section_stalk x'
  have := hU.isLocalization_stalk x'
  have hreg := IsRegularRing.isRegularLocalRing_localization (hU.primeIdealOf x').asIdeal
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv
    (hU.primeIdealOf x').asIdeal.primeCompl (X.presheaf.stalk (x' : X))
    (Localization.AtPrime (hU.primeIdealOf x').asIdeal)).toRingEquiv.symm

/-- If `X ⟶ Spec R` is smooth and `R` is a regular ring, for instance a field, then every stalk of
`X` is a domain. -/
theorem isDomain_stalk_of_smooth {R : CommRingCat.{u}} [IsRegularRing R]
    (f : X ⟶ Spec R) [Smooth f] (x : X) : IsDomain (X.presheaf.stalk x) :=
  have := isRegularLocalRing_stalk_of_smooth f x
  IsRegularLocalRing.isDomain _

/-- If the stalk of a scheme at `x` is a domain, the generizations of `x` form an irreducible set:
it is the image of `Spec` of the stalk. -/
theorem isIrreducible_setOf_specializes (x : X) [IsDomain (X.presheaf.stalk x)] :
    IsIrreducible {y | y ⤳ x} := by
  rw [← Scheme.range_fromSpecStalk, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ (X.fromSpecStalk x).continuous.continuousOn

/-- If the stalk of a scheme at `x` is a domain, every irreducible component through `x` is the
closure of the generizations of `x`; so there is exactly one. -/
theorem eq_closure_setOf_specializes {x : X} [IsDomain (X.presheaf.stalk x)] {Z : Set X}
    (hZ : Z ∈ irreducibleComponents X) (hx : x ∈ Z) : Z = closure {y | y ⤳ x} := by
  have hη := hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  refine hZ.eq_of_subset (isIrreducible_setOf_specializes x).closure ?_
  rw [← hη.def]
  exact closure_mono (Set.singleton_subset_iff.mpr (hη.specializes hx))

section Domain

variable [∀ x : X, IsDomain (X.presheaf.stalk x)]

/-- In a scheme whose stalks are domains, two irreducible components with a common point are
equal. -/
theorem eq_of_mem_irreducibleComponents_of_mem {Z Z' : Set X} (hZ : Z ∈ irreducibleComponents X)
    (hZ' : Z' ∈ irreducibleComponents X) {x : X} (hx : x ∈ Z) (hx' : x ∈ Z') : Z = Z' :=
  (eq_closure_setOf_specializes hZ hx).trans (eq_closure_setOf_specializes hZ' hx').symm

/-- In a scheme whose stalks are domains, distinct irreducible components are disjoint. -/
theorem disjoint_of_mem_irreducibleComponents {Z Z' : Set X} (hZ : Z ∈ irreducibleComponents X)
    (hZ' : Z' ∈ irreducibleComponents X) (h : Z ≠ Z') : Disjoint Z Z' :=
  Set.disjoint_left.mpr fun _ hx hx' ↦ h (eq_of_mem_irreducibleComponents_of_mem hZ hZ' hx hx')

/-- In a locally noetherian scheme whose stalks are domains, every irreducible component is open
and closed. -/
theorem isClopen_of_mem_irreducibleComponents [IsLocallyNoetherian X] {Z : Set X}
    (hZ : Z ∈ irreducibleComponents X) : IsClopen Z := by
  refine ⟨isClosed_of_mem_irreducibleComponents Z hZ, isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU : IsAffineOpen U := hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace U :=
    noetherianSpace_of_surjective _ hU.isoSpec.inv.continuous hU.isoSpec.inv.homeomorph.surjective
  -- the closures in `X` of the irreducible components of `U` that miss `Z`
  let F : Set X := ⋃ C ∈ {C ∈ irreducibleComponents U | Disjoint (closure (Subtype.val '' C)) Z},
    closure (Subtype.val '' C)
  have hF : IsClosed F := by
    refine Set.Finite.isClosed_biUnion ?_ fun _ _ ↦ isClosed_closure
    exact (NoetherianSpace.finite_irreducibleComponents (α := U)).subset fun _ h ↦ h.1
  refine ⟨U ∩ Fᶜ, fun y ⟨hyU, hyF⟩ ↦ ?_, U.isOpen.inter hF.isOpen_compl, hxU, ?_⟩
  · by_contra hyZ
    obtain ⟨C, hC, hyC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      ({⟨y, hyU⟩} : Set U) isIrreducible_singleton
    obtain ⟨Z', hZ', hCZ'⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (closure (Subtype.val '' C)) (hC.1.image _ continuous_subtype_val.continuousOn).closure
    have hyZ' : y ∈ Z' := hCZ' (subset_closure ⟨⟨y, hyU⟩, hyC rfl, rfl⟩)
    have hne : Z' ≠ Z := fun h ↦ hyZ (h ▸ hyZ')
    refine hyF (Set.mem_biUnion (x := C) ⟨hC, ?_⟩ (subset_closure ⟨⟨y, hyU⟩, hyC rfl, rfl⟩))
    exact (disjoint_of_mem_irreducibleComponents hZ' hZ hne).mono_left hCZ'
  · intro hxF
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hxF
    exact Set.disjoint_left.mp hC.2 hxC hx

/-- In a locally noetherian scheme whose stalks are domains, the connected component of a point is
its irreducible component. -/
theorem connectedComponent_eq_irreducibleComponent [IsLocallyNoetherian X] (x : X) :
    connectedComponent x = irreducibleComponent x :=
  ((isClopen_of_mem_irreducibleComponents (irreducibleComponent_mem_irreducibleComponents x)
    ).connectedComponent_subset mem_irreducibleComponent).antisymm
    irreducibleComponent_subset_connectedComponent

end Domain

section Smooth

variable {R : CommRingCat.{u}} [IsRegularRing R] (f : X ⟶ Spec R) [Smooth f]

include f in
/-- A scheme smooth over a regular ring is locally noetherian. -/
theorem isLocallyNoetherian_of_smooth : IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian f

include f in
/-- **Components of smooth schemes.** For a scheme smooth over a regular ring, in particular over a
field, every irreducible component is open and closed. -/
theorem isClopen_of_mem_irreducibleComponents_of_smooth {Z : Set X}
    (hZ : Z ∈ irreducibleComponents X) : IsClopen Z :=
  have := isLocallyNoetherian_of_smooth f
  have := isDomain_stalk_of_smooth f
  isClopen_of_mem_irreducibleComponents hZ

include f in
/-- For a scheme smooth over a regular ring, in particular over a field, the connected components
are the irreducible components. -/
theorem connectedComponent_eq_irreducibleComponent_of_smooth (x : X) :
    connectedComponent x = irreducibleComponent x :=
  have := isLocallyNoetherian_of_smooth f
  have := isDomain_stalk_of_smooth f
  connectedComponent_eq_irreducibleComponent x

end Smooth

end AlgebraicGeometry
