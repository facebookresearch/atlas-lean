/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedTensor.ProjectiveComputation
public import MathlibExt.Algebra.Homology.DerivedTensor.ExtendCoefficients

/-!
# Projective computation of derived tensor homology in every degree

An actual projective resolution computes the integer cochain tensor model in
degree `-n` by ordinary `Tor_n`. Native projective-resolution computation,
the actual tensor-with-single comparison, and extension homology supply all
four maps in the comparison. Coefficient modules are arbitrary.

The existing degree-one exports are retained. The new comparison works in
degree zero and every positive degree and is natural in the whole coefficient
functor. Naturality in the resolved argument and independence of the chosen
resolution are established in the next module.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- Native computation of Tor in any degree is natural in all coefficient modules. -/
def projectiveTorNatIso {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    ((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).obj M ≅
      coefficientComplexFamily (ComplexShape.down ℕ) Q.complex ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n :=
  NatIso.ofComponents
    (fun N => Q.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N) n)
    (fun {N N'} g => by
      change (NatTrans.leftDerived ((curriedTensor (ModuleCat.{u} R)).flip.map g) n).app M ≫
          (Q.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N') n).hom = _
      rw [ProjectiveResolution.leftDerived_app_eq
        ((curriedTensor (ModuleCat.{u} R)).flip.map g) Q n]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- The forward native Tor comparison is the supplied resolution's computation map. -/
@[simp]
theorem projectiveTorNatIso_hom_app {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (N : ModuleCat.{u} R) (n : ℕ) :
    (projectiveTorNatIso Q n).hom.app N =
      (Q.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N) n).hom := rfl

/-- The inverse native Tor comparison is the supplied resolution's inverse computation. -/
@[simp]
theorem projectiveTorNatIso_inv_app {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (N : ModuleCat.{u} R) (n : ℕ) :
    (projectiveTorNatIso Q n).inv.app N =
      (Q.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N) n).inv := rfl

namespace KFlatReplacement

variable [HasDerivedCategory (ModuleCat.{u} R)] (P : KFlatReplacement R)

/-- An actual projective resolution computes model homology without exposing
an additional K-flatness typeclass premise to its clients. -/
def projectiveResolutionHomologyIso {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (N : ModuleCat.{u} R) (n : ℕ) :
    ((P.tensorHomology (-(n : ℤ))).obj M).obj N ≅
      (projectiveCochain Q ⊗ (moduleComplex (R := R)).obj N).homology (-(n : ℤ)) := by
  letI : IsKFlat (projectiveCochain Q) := P.isKFlat_extend_projective Q.complex
  exact P.homologyComputationIso (projectiveAugmentation Q) N (-(n : ℤ))

/-- The actual projective-resolution homology computation is a natural
isomorphism in arbitrary coefficient modules. -/
def projectiveResolutionHomologyNatIso {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (n : ℕ) :
    (P.tensorHomology (-(n : ℤ))).obj M ≅
      computedHomologyFunctor (projectiveCochain Q) (-(n : ℤ)) := by
  letI : IsKFlat (projectiveCochain Q) := P.isKFlat_extend_projective Q.complex
  exact P.homologyComputationNatIso (projectiveAugmentation Q) (-(n : ℤ))

/-- The coefficient natural isomorphism retains its actual projective component. -/
@[simp]
theorem projectiveResolutionHomologyNatIso_hom_app {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (N : ModuleCat.{u} R) (n : ℕ) :
    (P.projectiveResolutionHomologyNatIso Q n).hom.app N =
      (P.projectiveResolutionHomologyIso Q N n).hom := rfl

/-- The model's degree -n homology is ordinary Tor in degree n, computed through
the actual projective resolution. No coefficient flatness is required. -/
def projectiveResolutionTorNatIso {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (n : ℕ) :
    (P.tensorHomology (-(n : ℤ))).obj M ≅
    ((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).obj M :=
  P.projectiveResolutionHomologyNatIso Q n ≪≫
    Functor.isoWhiskerRight (tensorSingleNatIso (projectiveCochain Q))
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R)
        (ComplexShape.up ℤ) (-(n : ℤ))) ≪≫
    coefficientExtendHomologyNatIso Q.complex n ≪≫ (projectiveTorNatIso Q n).symm

/-- The comparison retains its actual homology, tensor-single, extension, and Tor maps. -/
theorem projectiveResolutionTorNatIso_hom_app {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (N : ModuleCat.{u} R) (n : ℕ) :
    (P.projectiveResolutionTorNatIso Q n).hom.app N =
      (P.projectiveResolutionHomologyIso Q N n).hom ≫
        HomologicalComplex.homologyMap (tensorSingleIso (projectiveCochain Q) N).hom
          (-(n : ℤ)) ≫
        (coefficientExtendHomologyIso ComplexShape.embeddingDownNat Q.complex N
          n (-(n : ℤ)) rfl).hom ≫
        (Q.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N) n).inv := rfl

/-- The inverse comparison retains the same actual maps in reverse order. -/
theorem projectiveResolutionTorNatIso_inv_app {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (N : ModuleCat.{u} R) (n : ℕ) :
    (P.projectiveResolutionTorNatIso Q n).inv.app N =
      (Q.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N) n).hom ≫
        (coefficientExtendHomologyIso ComplexShape.embeddingDownNat Q.complex N
          n (-(n : ℤ)) rfl).inv ≫
        HomologicalComplex.homologyMap (tensorSingleIso (projectiveCochain Q) N).inv
          (-(n : ℤ)) ≫
        (P.projectiveResolutionHomologyIso Q N n).inv := rfl

/-- Every actual coefficient map commutes with the model-to-Tor comparison. -/
@[reassoc]
theorem projectiveResolutionTorNatIso_coefficient_naturality {M N N' : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (g : N ⟶ N') (n : ℕ) :
    ((P.tensorHomology (-(n : ℤ))).obj M).map g ≫
        (P.projectiveResolutionTorNatIso Q n).hom.app N' =
      (P.projectiveResolutionTorNatIso Q n).hom.app N ≫
        (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).obj M).map g :=
  (P.projectiveResolutionTorNatIso Q n).hom.naturality g

/-- The inverse model-to-Tor comparison preserves every actual coefficient map. -/
@[reassoc]
theorem projectiveResolutionTorNatIso_inv_coefficient_naturality {M N N' : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (g : N ⟶ N') (n : ℕ) :
    (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).obj M).map g ≫
        (P.projectiveResolutionTorNatIso Q n).inv.app N' =
      (P.projectiveResolutionTorNatIso Q n).inv.app N ≫
        ((P.tensorHomology (-(n : ℤ))).obj M).map g :=
  (P.projectiveResolutionTorNatIso Q n).inv.naturality g

/-- Composing with the original project's native Tor computation recovers the
actual tensor and extension homology route. -/
theorem projectiveResolutionTorNatIso_hom_comp_native {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (N : ModuleCat.{u} R) (n : ℕ) :
    (P.projectiveResolutionTorNatIso Q n).hom.app N ≫
        (Q.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N) n).hom =
      (P.projectiveResolutionHomologyIso Q N n).hom ≫
        HomologicalComplex.homologyMap (tensorSingleIso (projectiveCochain Q) N).hom
          (-(n : ℤ)) ≫
        (coefficientExtendHomologyIso ComplexShape.embeddingDownNat Q.complex N
          n (-(n : ℤ)) rfl).hom := by
  rw [projectiveResolutionTorNatIso_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Higher model tensor homology vanishes when the resolved module is projective,
even for a nonflat coefficient module. -/
theorem isZero_tensorHomology_projective_succ (M N : ModuleCat.{u} R)
    [Projective M] (n : ℕ) :
    IsZero (((P.tensorHomology (-((n + 1 : ℕ) : ℤ))).obj M).obj N) :=
  IsZero.of_iso
    (CategoryTheory.Functor.isZero_leftDerived_obj_projective_succ
      ((curriedTensor (ModuleCat.{u} R)).flip.obj N) n M)
    ((P.projectiveResolutionTorNatIso (ProjectiveResolution.self M) (n + 1)).app N)

end KFlatReplacement

end ModuleCat.DerivedTensor
