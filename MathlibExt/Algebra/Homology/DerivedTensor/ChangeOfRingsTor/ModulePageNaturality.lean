/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ModuleComparison

/-!
# Earned E₂ module-input naturality for change-of-rings Tor

A comparison of the actual native projective resolutions preserves the input module map.
The strict CE comparison therefore preserves its actual row-homology augmentation. The
existing signed E₂ chart, split-row homology comparison and native projective-resolution
computation identify its actual page-two map with outer Tor of the inner S-module Tor map.
The same result holds for every projective lift and strict CE comparison supplied by the
native existence theorems; no desired page compatibility is an input field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]
  {f : R →+* S} {M M' : ModuleCat.{u} R} {g : M ⟶ M'}

/-- The actual extended projective-resolution comparison computes the genuine S-module
inner Tor map, using its original R-module augmentation law. -/
theorem extendedResolutionHomology_innerTor_naturality
    (d : ModuleComparison f g) (q : ℕ) :
    (letI := scalarExtension_additive f
      HomologicalComplex.homologyMap (extendedResolutionMap f d.resolutionHom) q ≫
          ((projectiveResolution M').isoLeftDerivedObj (scalarExtension f) q).inv =
        ((projectiveResolution M).isoLeftDerivedObj (scalarExtension f) q).inv ≫
          (innerScalarTor f q).map g) := by
  letI := scalarExtension_additive f
  exact (ProjectiveResolution.isoLeftDerivedObj_inv_naturality g
    (projectiveResolution M) (projectiveResolution M') d.resolutionHom d.comm_π_zero
    (scalarExtension f) q).symm

/-- The actual E₂ chart preserves the module input map induced by every genuine comparison. -/
theorem secondPageDerivedIso_module_naturality
    (d : ModuleComparison f g) (N : ModuleCat.{u} S) (p q : ℕ) :
    ((moduleSequenceMap d N).hom 2).f (p, q) ≫ (secondPageDerivedIso f N M' p q).hom =
      (secondPageDerivedIso f N M p q).hom ≫
        (outerCoefficientTor f N p).map ((innerScalarTor f q).map g) := by
  letI := scalarExtension_additive f
  let P := cartanEilenbergModel f M
  let P' := cartanEilenbergModel f M'
  let Q := P.cartanEilenbergVerticalHomologyResolution q
  let Q' := P'.cartanEilenbergVerticalHomologyResolution q
  let ρ := d.ceHom.verticalHomologyResolutionHom q
  let H := coefficientTensor f N
  let T := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.down ℕ) p
  let a := (coefficientBicomplex f N M).partialTotalSecondPageVerticalHomologyIso p q
  let a' := (coefficientBicomplex f N M').partialTotalSecondPageVerticalHomologyIso p q
  let b := T.mapIso (verticalHomologyComplexMapFunctorIso P.bicomplex q P.rowComplexSplitting H)
  let b' := T.mapIso (verticalHomologyComplexMapFunctorIso P'.bicomplex q P'.rowComplexSplitting H)
  let c := (Q.isoLeftDerivedObj H p).symm
  let c' := (Q'.isoLeftDerivedObj H p).symm
  let v := ((projectiveResolution M).isoLeftDerivedObj (scalarExtension f) q).symm
  let v' := ((projectiveResolution M').isoLeftDerivedObj (scalarExtension f) q).symm
  let e := (H.leftDerived p).mapIso v
  let e' := (H.leftDerived p).mapIso v'
  let m₀ := ((moduleSequenceMap d N).hom 2).f (p, q)
  let m₁ := T.map (verticalHomologyComplexMap (moduleBicomplexMap d N) q)
  let m₂ := T.map ((H.mapHomologicalComplex (.down ℕ)).map ρ.hom)
  let m₃ := (H.leftDerived p).map
    (HomologicalComplex.homologyMap (extendedResolutionMap f d.resolutionHom) q)
  let m₄ := (outerCoefficientTor f N p).map ((innerScalarTor f q).map g)
  have ha : m₀ ≫ a'.hom = a.hom ≫ m₁ :=
    partialTotalSecondPageVerticalHomologyIso_naturality (moduleBicomplexMap d N) p q
  have hb : m₁ ≫ b'.hom = b.hom ≫ m₂ := by
    have h := congrArg T.map (verticalHomologyComplexMapFunctorIso_naturality
      P.rowComplexSplitting P'.rowComplexSplitting d.ceHom.bicomplexHom q H)
    simpa only [Functor.map_comp] using h
  have hρ : ρ.hom.f 0 ≫ Q'.π.f 0 = Q.π.f 0 ≫
      HomologicalComplex.homologyMap (extendedResolutionMap f d.resolutionHom) q := by
    simpa only [ChainComplex.single₀_map_f_zero] using ρ.hom_f_zero_comp_π_f_zero
  have hc : m₂ ≫ c'.hom = c.hom ≫ m₃ :=
    (ProjectiveResolution.isoLeftDerivedObj_inv_naturality
      (HomologicalComplex.homologyMap (extendedResolutionMap f d.resolutionHom) q)
      Q Q' ρ.hom hρ H p).symm
  have he : m₃ ≫ e'.hom = e.hom ≫ m₄ := by
    have h := congrArg (H.leftDerived p).map (extendedResolutionHomology_innerTor_naturality d q)
    simpa only [Functor.map_comp] using h
  have sa : CommSq a.hom m₀ m₁ a'.hom := ⟨ha.symm⟩
  have sb : CommSq b.hom m₁ m₂ b'.hom := ⟨hb.symm⟩
  have sc : CommSq c.hom m₂ m₃ c'.hom := ⟨hc.symm⟩
  have se : CommSq e.hom m₃ m₄ e'.hom := ⟨he.symm⟩
  change m₀ ≫ (a'.hom ≫ b'.hom ≫ c'.hom ≫ e'.hom) =
    (a.hom ≫ b.hom ≫ c.hom ≫ e.hom) ≫ m₄
  exact (sa.horiz_comp (sb.horiz_comp (sc.horiz_comp se))).w.symm

/-- The E₂ comparison with ordinary restricted S-Tor retains the genuine inner S-module map. -/
theorem secondPageTorIso_module_naturality
    (d : ModuleComparison f g) (N : ModuleCat.{u} S) (p q : ℕ) :
    ((moduleSequenceMap d N).hom 2).f (p, q) ≫ (secondPageTorIso f N M' p q).hom =
      (secondPageTorIso f N M p q).hom ≫ (ModuleCat.restrictScalars f).map
        ((((curriedTensor (ModuleCat.{u} S)).obj N).leftDerived p).map
          ((innerScalarTor f q).map g)) := by
  have ha := secondPageDerivedIso_module_naturality d N p q
  have hb := (outerTorRestrictionIso f N p).hom.naturality ((innerScalarTor f q).map g)
  change _ ≫ ((secondPageDerivedIso f N M' p q).hom ≫
      (outerTorRestrictionIso f N p).hom.app _) =
    ((secondPageDerivedIso f N M p q).hom ≫ (outerTorRestrictionIso f N p).hom.app _) ≫ _
  rw [← Category.assoc, ha, Category.assoc, hb, ← Category.assoc]

/-- The inverse E₂ chart preserves the same module input map. -/
theorem secondPageDerivedIso_inv_module_naturality
    (d : ModuleComparison f g) (N : ModuleCat.{u} S) (p q : ℕ) :
    (outerCoefficientTor f N p).map ((innerScalarTor f q).map g) ≫
        (secondPageDerivedIso f N M' p q).inv =
      (secondPageDerivedIso f N M p q).inv ≫ ((moduleSequenceMap d N).hom 2).f (p, q) := by
  have h := congrArg (fun a => (secondPageDerivedIso f N M p q).inv ≫ a ≫
    (secondPageDerivedIso f N M' p q).inv) (secondPageDerivedIso_module_naturality d N p q)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h.symm

end ModuleCat.DerivedTensor.ChangeOfRingsTor
