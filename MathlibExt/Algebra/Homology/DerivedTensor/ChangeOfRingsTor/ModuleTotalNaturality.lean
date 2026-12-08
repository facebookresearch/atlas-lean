/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ModulePageNaturality

/-!
# Ordinary Tor abutment naturality in the module input

The generic strict CE comparison preserves the original mapped total augmentation. The
native composite-complex and projective-resolution comparisons then identify its actual
total-homology map with the ordinary left-derived composite module map. The already earned
balanced tensor comparison identifies that composite map with ordinary R-Tor.

The endpoint comparison is natural on the same actual total map. No desired abutment or
ordinary derived-composition naturality law is supplied as input; the only data are the
actual augmentation-preserving chain lift and strict CE comparison.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]
  {f : R →+* S} {M M' : ModuleCat.{u} R} {g : M ⟶ M'}

/-- The actual CE total-homology map computes the ordinary R-Tor input map. -/
theorem totalHomologyTorIso_module_naturality
    (d : ModuleComparison f g) (N : ModuleCat.{u} S) (n : ℕ) :
    HomologicalComplex.homologyMap (moduleTotalMap d N) n ≫
        (totalHomologyTorIso f N M' n).hom =
      (totalHomologyTorIso f N M n).hom ≫ moduleTorMap f N g n := by
  letI := scalarExtension_additive f
  letI := totalAugmentation_quasiIso f N M
  letI := totalAugmentation_quasiIso f N M'
  let P := cartanEilenbergModel f M
  let P' := cartanEilenbergModel f M'
  let Q := projectiveResolution M
  let Q' := projectiveResolution M'
  let H := coefficientTensor f N
  let T := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.down ℕ) n
  let a := asIso (T.map (P.mappedTotalAugmentation H))
  let a' := asIso (T.map (P'.mappedTotalAugmentation H))
  let χ := Functor.mapHomologicalComplexCompIso
    (Iso.refl (scalarExtension f ⋙ H)) (.down ℕ)
  let b := T.mapIso ((χ.app Q.complex).symm)
  let b' := T.mapIso ((χ.app Q'.complex).symm)
  let c := (Q.isoLeftDerivedObj (scalarExtension f ⋙ H) n).symm
  let c' := (Q'.isoLeftDerivedObj (scalarExtension f ⋙ H) n).symm
  let e := (compositeOrdinaryTorIso f N n).app M
  let e' := (compositeOrdinaryTorIso f N n).app M'
  let m₀ := T.map (moduleTotalMap d N)
  let m₁ := T.map ((H.mapHomologicalComplex (.down ℕ)).map
    (extendedResolutionMap f d.resolutionHom))
  let m₂ := T.map (((scalarExtension f ⋙ H).mapHomologicalComplex (.down ℕ)).map d.resolutionHom)
  let m₃ := ((scalarExtension f ⋙ H).leftDerived n).map g
  let m₄ := moduleTorMap f N g n
  have ha : m₀ ≫ a'.hom = a.hom ≫ m₁ := by
    have h := congrArg T.map (d.ceHom.mappedTotalAugmentation_naturality H)
    simpa only [Functor.map_comp] using h
  have hχ : (H.mapHomologicalComplex (.down ℕ)).map
        (extendedResolutionMap f d.resolutionHom) ≫ (χ.app Q'.complex).inv =
      (χ.app Q.complex).inv ≫
        ((scalarExtension f ⋙ H).mapHomologicalComplex (.down ℕ)).map d.resolutionHom :=
    χ.inv.naturality d.resolutionHom
  have hb : m₁ ≫ b'.hom = b.hom ≫ m₂ := by
    simpa only [Functor.map_comp] using congrArg T.map hχ
  have hc : m₂ ≫ c'.hom = c.hom ≫ m₃ :=
    (ProjectiveResolution.isoLeftDerivedObj_inv_naturality g Q Q'
      d.resolutionHom d.comm_π_zero (scalarExtension f ⋙ H) n).symm
  have he : m₃ ≫ e'.hom = e.hom ≫ m₄ := (compositeOrdinaryTorIso f N n).hom.naturality g
  have sa : CommSq a.hom m₀ m₁ a'.hom := ⟨ha.symm⟩
  have sb : CommSq b.hom m₁ m₂ b'.hom := ⟨hb.symm⟩
  have sc : CommSq c.hom m₂ m₃ c'.hom := ⟨hc.symm⟩
  have se : CommSq e.hom m₃ m₄ e'.hom := ⟨he.symm⟩
  change m₀ ≫ (a'.hom ≫ b'.hom ≫ c'.hom ≫ e'.hom) =
    (a.hom ≫ b.hom ≫ c.hom ≫ e.hom) ≫ m₄
  exact (sa.horiz_comp (sb.horiz_comp (sc.horiz_comp se))).w.symm

/-- The actual spectral endpoint map computes the ordinary R-Tor module-input map. -/
theorem endpointTorIso_module_naturality
    (d : ModuleComparison f g) (N : ModuleCat.{u} S) (n : ℕ) :
    moduleEndpointMap d N n ≫ (endpointTorIso f N M' n).hom =
      (endpointTorIso f N M n).hom ≫ moduleTorMap f N g n := by
  have ha := partialTotalSpectralAbutmentHomologyIso_naturality (moduleBicomplexMap d N) n
  have hb := totalHomologyTorIso_module_naturality d N n
  change _ ≫ (((coefficientBicomplex f N M').partialTotalSpectralAbutmentHomologyIso n).hom ≫
      (totalHomologyTorIso f N M' n).hom) =
    (((coefficientBicomplex f N M).partialTotalSpectralAbutmentHomologyIso n).hom ≫
      (totalHomologyTorIso f N M n).hom) ≫ _
  rw [← Category.assoc, ha, Category.assoc, hb, ← Category.assoc]

/-- The inverse endpoint chart preserves the same ordinary R-Tor module map. -/
theorem endpointTorIso_inv_module_naturality
    (d : ModuleComparison f g) (N : ModuleCat.{u} S) (n : ℕ) :
    moduleTorMap f N g n ≫ (endpointTorIso f N M' n).inv =
      (endpointTorIso f N M n).inv ≫ moduleEndpointMap d N n := by
  have h := congrArg (fun a => (endpointTorIso f N M n).inv ≫ a ≫
    (endpointTorIso f N M' n).inv) (endpointTorIso_module_naturality d N n)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h.symm

end ModuleCat.DerivedTensor.ChangeOfRingsTor
