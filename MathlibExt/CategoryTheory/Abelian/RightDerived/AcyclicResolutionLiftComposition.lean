/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.AcyclicResolutionNaturality

/-!
# Composition of lifts between acyclic resolutions

Two augmentation-compatible lifts may compose to a different cochain map from
a direct lift of the composite object map. For termwise acyclic resolutions,
the canonical comparisons show that the two maps induce the same cohomology
map. No equality or homotopy of the cochain lifts is an assumption.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- A direct lift of `f ≫ g` induces the composite of the cohomology maps of
actual lifts of `f` and `g`, when all three coaugmented complexes are termwise
acyclic for the additive left-exact coefficient functor. -/
theorem rightDerivedAcyclicLift_comp (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {X Y Z : C} (I J K : CochainComplex C ℕ)
    (ι : (CochainComplex.single₀ C).obj X ⟶ I)
    (κ : (CochainComplex.single₀ C).obj Y ⟶ J)
    (ζ : (CochainComplex.single₀ C).obj Z ⟶ K)
    [QuasiIso ι] [QuasiIso κ] [QuasiIso ζ]
    (hI : ∀ q j : ℕ, IsZero ((F.rightDerived (j + 1)).obj (I.X q)))
    (hJ : ∀ q j : ℕ, IsZero ((F.rightDerived (j + 1)).obj (J.X q)))
    (hK : ∀ q j : ℕ, IsZero ((F.rightDerived (j + 1)).obj (K.X q)))
    (f : X ⟶ Y) (g : Y ⟶ Z) (a : I ⟶ J) (b : J ⟶ K) (c : I ⟶ K)
    (ha : ι ≫ a = (CochainComplex.single₀ C).map f ≫ κ)
    (hb : κ ≫ b = (CochainComplex.single₀ C).map g ≫ ζ)
    (hc : ι ≫ c = (CochainComplex.single₀ C).map (f ≫ g) ≫ ζ) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map c) n =
      HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map a) n ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map b) n := by
  let R := F.rightDerived n
  let eI := F.rightDerivedObjIsoHomologyOfAcyclicResolution I ι hI n
  let eJ := F.rightDerivedObjIsoHomologyOfAcyclicResolution J κ hJ n
  let eK := F.rightDerivedObjIsoHomologyOfAcyclicResolution K ζ hK n
  let mA := HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map a) n
  let mB := HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map b) n
  let mC := HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map c) n
  have hA := F.rightDerivedObjIsoHomologyOfAcyclicResolution_naturality
    I J ι κ hI hJ f a ha n
  have hB := F.rightDerivedObjIsoHomologyOfAcyclicResolution_naturality
    J K κ ζ hJ hK g b hb n
  have hC := F.rightDerivedObjIsoHomologyOfAcyclicResolution_naturality
    I K ι ζ hI hK (f ≫ g) c hc n
  change R.map f ≫ eJ.hom = eI.hom ≫ mA at hA
  change R.map g ≫ eK.hom = eJ.hom ≫ mB at hB
  change R.map (f ≫ g) ≫ eK.hom = eI.hom ≫ mC at hC
  apply (cancel_epi eI.hom).1
  change eI.hom ≫ mC = eI.hom ≫ (mA ≫ mB)
  calc
    _ = R.map (f ≫ g) ≫ eK.hom := hC.symm
    _ = R.map f ≫ (R.map g ≫ eK.hom) := by
      rw [R.map_comp]
      simp only [Category.assoc]
    _ = R.map f ≫ (eJ.hom ≫ mB) := congrArg (fun t => R.map f ≫ t) hB
    _ = (eI.hom ≫ mA) ≫ mB := by rw [← Category.assoc, hA]
    _ = _ := by simp only [Category.assoc]

end CategoryTheory.Functor
