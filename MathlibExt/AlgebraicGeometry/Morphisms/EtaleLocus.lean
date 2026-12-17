/-
Copyright (c) 2024 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

/-
Portions of this file are adapted from:

`Mathlib/AlgebraicGeometry/Morphisms/Smooth.lean` (Mathlib):
Copyright (c) 2024 Christian Merten. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Christian Merten
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Etale.Locus

/-!
# The étale locus of a morphism of schemes

For a morphism `f : X ⟶ Y` locally of finite presentation, `Scheme.Hom.etaleLocus f` is the open
set of points `x` where the stalk map `𝒪_{Y,f x} → 𝒪_{X,x}` is formally étale: the points where
`f` is étale. This is the étale counterpart of Mathlib's `Scheme.Hom.smoothLocus`, and its proofs
follow those of `Mathlib/AlgebraicGeometry/Morphisms/Smooth.lean`, with Mathlib's ring-level
`Algebra.etaleLocus` in place of `Algebra.smoothLocus`.

## Main results

* `AlgebraicGeometry.formallyEtale_stalkMap_iff`: on affine charts, the stalk map at `x` is
  formally étale exactly when the ring map of the charts is étale at the prime of `x`.
* `AlgebraicGeometry.Scheme.Hom.etaleLocus_eq_top_iff`: `f` is étale exactly when its étale locus
  is everything.
* `AlgebraicGeometry.Scheme.Hom.preimage_etaleLocus_eq`: compatibility with open immersions.
* `AlgebraicGeometry.Spec.mem_etaleLocus_specMap_iff`: the affine case, `Algebra.IsEtaleAt`.
* `RingHom.FormallyEtale.respectsIso`, `AlgebraicGeometry.Scheme.Hom.etaleLocus_congr` and
  `AlgebraicGeometry.Scheme.Hom.mem_etaleLocus_comp_iff_of_isOpenImmersion`: formal étaleness
  respects isomorphisms, and the étale locus is unchanged by rewriting a morphism or by composing it
  with an open immersion of the target.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

open RingHom

variable {X Y : Scheme.{u}}

/-- Formal étaleness of ring homomorphisms respects isomorphisms: composing a formally étale ring
homomorphism on either side with an isomorphism of commutative rings gives a formally étale ring
homomorphism. -/
theorem _root_.RingHom.FormallyEtale.respectsIso : RingHom.RespectsIso @RingHom.FormallyEtale := by
  refine RingHom.StableUnderComposition.respectsIso
    (fun _ _ _ _ _ _ f g hf hg => RingHom.FormallyEtale.comp hf hg) fun {R S} _ _ e => ?_
  let := e.toRingHom.toAlgebra
  exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl)

/-- On affine charts, the stalk map is formally étale exactly at the étale primes: let
`f : X ⟶ Y` be a morphism of schemes, `U` an affine open of `Y`, `V` an affine open of `X` with
`V ≤ f ⁻¹ᵁ U`, and `x` a point of `V`. Then the stalk map `𝒪_{Y,f x} → 𝒪_{X,x}` of `f` is formally
étale if and only if the prime of `x` in `Γ(X, V)` lies in the étale locus
`Algebra.etaleLocus Γ(Y, U) Γ(X, V)` of the ring map `Γ(Y, U) → Γ(X, V)` induced by `f`. -/
theorem formallyEtale_stalkMap_iff {f : X ⟶ Y} {x : X} (U : Y.Opens)
    (hU : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    (hx : x ∈ V) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    (f.stalkMap x).hom.FormallyEtale ↔
      hV.primeIdealOf ⟨x, hx⟩ ∈ Algebra.etaleLocus Γ(Y, U) Γ(X, V) := by
  let := (f.appLE U V hVU).hom.toAlgebra
  let p := (hU.primeIdealOf ⟨f x, hVU hx⟩).asIdeal
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have : q.LiesOver p :=
    ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx).1).symm⟩
  let := Localization.AtPrime.algebraOfLiesOver p q
  trans Algebra.FormallyEtale (Localization.AtPrime p) (Localization.AtPrime q)
  · rw [← formallyEtale_algebraMap]
    exact RingHom.FormallyEtale.respectsIso.arrow_mk_iso_iff
      (IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hx)
  · exact Algebra.FormallyEtale.iff_restrictScalars.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private lemma exists_etale_of_formallyEtale_stalk
    (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    (x : X) (H : (f.stalkMap x).hom.FormallyEtale) :
    ∃ (U : Y.Opens) (_ : IsAffineOpen U) (V : X.Opens) (_ : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U),
      x ∈ V ∧ (f.appLE U V hVU).hom.Etale := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage f.continuous)
  have := f.finitePresentation_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  have : Algebra.IsEtaleAt _ _ := (formallyEtale_stalkMap_iff U hU V hV hVU hxV).mp H
  obtain ⟨r, hrx, hr⟩ := Algebra.exists_etale_of_isEtaleAt (R := Γ(Y, U))
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  refine ⟨_, hU, _, hV.basicOpen r, (X.basicOpen_le r).trans hVU, ?_, ?_⟩
  · rwa [← PrimeSpectrum.mem_basicOpen, IsAffineOpen.primeIdealOf,
      ← hV.fromSpec_preimage_basicOpen, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
      IsAffineOpen.isoSpec_hom, IsAffineOpen.toSpecΓ_fromSpec] at hrx
  · have := hV.isLocalization_basicOpen r
    rw [← RingHom.etale_algebraMap] at hr
    convert
      RingHom.Etale.propertyIsLocal.respectsIso.1 _
        (IsLocalization.algEquiv (.powers r) _ Γ(X, X.basicOpen r)).toRingEquiv hr
    ext
    dsimp
    simp only [IsScalarTower.algebraMap_apply Γ(Y, U) Γ(X, V) (Localization _),
      IsLocalization.map_eq]
    simp only [algebraMap_toAlgebra, RingHomCompTriple.comp_apply, ← ConcreteCategory.comp_apply,
      Scheme.Hom.appLE_map]

/-- For a morphism of schemes `f : X ⟶ Y` locally of finite presentation, the set of points `x` of
`X` where the stalk map `𝒪_{Y,f x} → 𝒪_{X,x}` is formally étale is open. -/
theorem Scheme.Hom.isOpen_etaleLocus (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    IsOpen { x | (f.stalkMap x).hom.FormallyEtale } := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨U, hU, V, hV, hVU, hxV, H⟩ := exists_etale_of_formallyEtale_stalk f x hx
  algebraize [(f.appLE U V hVU).hom]
  exact ⟨V, fun y hy ↦ (formallyEtale_stalkMap_iff U hU V hV hVU hy).mpr
    (inferInstanceAs (Algebra.IsEtaleAt _ _)), V.2, hxV⟩

/-- The étale locus of a morphism of schemes `f : X ⟶ Y` locally of finite presentation: the open
subset of `X` of the points `x` where the stalk map `𝒪_{Y,f x} → 𝒪_{X,x}` is formally étale, that
is, the points where `f` is étale. -/
def Scheme.Hom.etaleLocus (f : X ⟶ Y) [LocallyOfFinitePresentation f] : X.Opens :=
  ⟨{ x | (f.stalkMap x).hom.FormallyEtale }, f.isOpen_etaleLocus⟩

/-- For a morphism of schemes `f : X ⟶ Y` locally of finite presentation, a point `x` of `X` lies in
the étale locus of `f` if and only if the stalk map `𝒪_{Y,f x} → 𝒪_{X,x}` of `f` is formally
étale. -/
theorem Scheme.Hom.mem_etaleLocus {f : X ⟶ Y} [LocallyOfFinitePresentation f] {x : X} :
    x ∈ f.etaleLocus ↔ (f.stalkMap x).hom.FormallyEtale := .rfl

/-- The étale locus of an étale morphism of schemes `f : X ⟶ Y` is all of `X`. -/
theorem Scheme.Hom.etaleLocus_eq_top (f : X ⟶ Y) [Etale f] : f.etaleLocus = ⊤ := by
  rw [← top_le_iff]
  rintro x -
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage f.continuous)
  have := f.etale_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  rw [Scheme.Hom.mem_etaleLocus, formallyEtale_stalkMap_iff U hU V hV hVU hxV]
  exact inferInstanceAs (Algebra.IsEtaleAt _ _)

set_option backward.isDefEq.respectTransparency.types false in
/-- A morphism of schemes `f : X ⟶ Y` locally of finite presentation is étale if and only if its
étale locus is all of `X`. -/
theorem Scheme.Hom.etaleLocus_eq_top_iff {f : X ⟶ Y} [LocallyOfFinitePresentation f] :
    f.etaleLocus = ⊤ ↔ Etale f := by
  refine ⟨fun H ↦ ?_, fun _ ↦ f.etaleLocus_eq_top⟩
  have : MorphismProperty.RespectsRight @Etale @IsOpenImmersion :=
    ⟨fun i hi g hg => by
      have := hi
      have := hg
      infer_instance⟩
  refine IsZariskiLocalAtSource.iff_exists_resLE.mpr fun x ↦ ?_
  obtain ⟨U, hU, V, hV, hVU, hxV, H⟩ :=
    exists_etale_of_formallyEtale_stalk f _ (H.ge (Set.mem_univ x))
  refine ⟨U, V, hxV, hVU, ?_⟩
  have : IsAffine _ := hU
  have : IsAffine _ := hV
  rw [HasRingHomProperty.iff_of_isAffine (P := @Etale)]
  exact (RingHom.Etale.propertyIsLocal.respectsIso.arrow_mk_iso_iff
    (arrowResLEAppIso f U V hVU)).mpr H

/-- The étale locus is compatible with restriction along an open immersion: for an open immersion
`f : U ⟶ X` and a morphism of schemes `g : X ⟶ Y` locally of finite presentation, the preimage
under `f` of the étale locus of `g` is the étale locus of `f ≫ g`. -/
theorem Scheme.Hom.preimage_etaleLocus_eq {U : Scheme.{u}}
    (f : U ⟶ X) (g : X ⟶ Y) [IsOpenImmersion f] [LocallyOfFinitePresentation g] :
    f ⁻¹ᵁ g.etaleLocus = (f ≫ g).etaleLocus := by
  ext x
  refine (RingHom.FormallyEtale.respectsIso.cancel_right_isIso _ (f.stalkMap x)).symm.trans ?_
  rw [← CommRingCat.hom_comp, ← stalkMap_comp]
  rfl

/-- The étale locus does not depend on how a morphism is written: for equal morphisms of schemes
`g = h : X ⟶ Y` locally of finite presentation, the étale loci of `g` and `h` are equal. -/
theorem Scheme.Hom.etaleLocus_congr {g h : X ⟶ Y} (hgh : g = h) [LocallyOfFinitePresentation g]
    [LocallyOfFinitePresentation h] : g.etaleLocus = h.etaleLocus := by
  subst hgh
  rfl

/-- The étale locus does not change under composition with an open immersion of the target: for
morphisms of schemes `g : X ⟶ Y` and `e : Y ⟶ Z` with `e` an open immersion and `g` and `g ≫ e`
locally of finite presentation, a point `x` of `X` lies in the étale locus of `g ≫ e` if and only
if it lies in the étale locus of `g`. -/
theorem Scheme.Hom.mem_etaleLocus_comp_iff_of_isOpenImmersion {Z : Scheme.{u}} (g : X ⟶ Y)
    (e : Y ⟶ Z) [IsOpenImmersion e] [LocallyOfFinitePresentation g]
    [LocallyOfFinitePresentation (g ≫ e)] (x : X) :
    x ∈ (g ≫ e).etaleLocus ↔ x ∈ g.etaleLocus := by
  rw [Scheme.Hom.mem_etaleLocus, Scheme.Hom.mem_etaleLocus, Scheme.Hom.stalkMap_comp]
  exact RingHom.FormallyEtale.respectsIso.cancel_left_isIso (e.stalkMap (g x)) (g.stalkMap x)

/-- The étale locus of a morphism of affine schemes: for an `R`-algebra `S` such that
`Spec S ⟶ Spec R` is locally of finite presentation, a point `x` of `Spec S` lies in the étale
locus of `Spec S ⟶ Spec R` if and only if `S` is étale over `R` at the prime `x`
(`Algebra.IsEtaleAt R x.asIdeal`). -/
theorem Spec.mem_etaleLocus_specMap_iff {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R S)))]
    (x : PrimeSpectrum S) :
    x ∈ (Spec.map (CommRingCat.ofHom (algebraMap R S))).etaleLocus ↔
      Algebra.IsEtaleAt R x.asIdeal := by
  let p := x.asIdeal.comap (algebraMap R S)
  have : x.asIdeal.LiesOver p := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p x.asIdeal
  trans Algebra.FormallyEtale (Localization.AtPrime p) (Localization.AtPrime x.asIdeal)
  · rw [← formallyEtale_algebraMap]
    exact RingHom.FormallyEtale.respectsIso.arrow_mk_iso_iff
      (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap R S)) x)
  · exact Algebra.FormallyEtale.iff_restrictScalars.symm

end AlgebraicGeometry
