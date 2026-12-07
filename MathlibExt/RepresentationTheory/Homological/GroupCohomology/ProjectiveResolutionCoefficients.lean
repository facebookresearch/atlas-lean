/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.LinearYonedaCoefficients
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Coefficient-natural computation of native group cohomology

The inhomogeneous cochain chart is natural because its inverse evaluates
the actual free generators. A native projective comparison with the bar
resolution then computes group cohomology naturally in the coefficient
representation. Its cohomology map does not depend on the chosen augmented
lift, and the original native cohomology map is retained in every square.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G]
variable {A B : Rep k G}

/-- Evaluation on the free bar generators commutes with every coefficient map. -/
@[reassoc]
lemma inhomogeneousCochainsIso_inv_coefficient (f : A ⟶ B) :
    ChainComplex.linearYonedaCoefficientMap k (Rep.barComplex k G) f ≫
        (inhomogeneousCochainsIso B).inv =
      (inhomogeneousCochainsIso A).inv ≫ cochainsMap (MonoidHom.id G) f := by
  apply HomologicalComplex.Hom.ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro h
  rfl

/-- The actual inhomogeneous Hom chart is natural before passing to cohomology. -/
@[reassoc]
lemma inhomogeneousCochainsIso_hom_coefficient (f : A ⟶ B) :
    cochainsMap (MonoidHom.id G) f ≫ (inhomogeneousCochainsIso B).hom =
      (inhomogeneousCochainsIso A).hom ≫
        ChainComplex.linearYonedaCoefficientMap k (Rep.barComplex k G) f := by
  apply (cancel_epi (inhomogeneousCochainsIso A).inv).1
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [← inhomogeneousCochainsIso_inv_coefficient f]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The native bar Hom complex and native inhomogeneous cochains agree as coefficient functors. -/
def inhomogeneousCochainsYonedaNatIso :
    cochainsFunctor k G ≅ ChainComplex.linearYonedaCoefficientFunctor k (Rep.barComplex k G) :=
  NatIso.ofComponents (fun A => inhomogeneousCochainsIso A)
    (fun f => inhomogeneousCochainsIso_hom_coefficient f)

/-- A coefficient-natural comparison using an actual projective resolution of the trivial module. -/
def projectiveResolutionNatIso
    (P : ProjectiveResolution (Rep.trivial k G k)) (n : ℕ) :
    functor k G n ≅ ChainComplex.linearYonedaHomologyFunctor k P.complex n :=
  isoWhiskerRight (inhomogeneousCochainsYonedaNatIso (k := k) (G := G))
      (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n) ≪≫
    ProjectiveResolution.coefficientHomologyNatIso k P (Rep.barResolution k G) n

/-- The component comparison is constructed from the native bar/projective homotopy. -/
abbrev projectiveResolutionIso
    (P : ProjectiveResolution (Rep.trivial k G k)) (A : Rep k G) (n : ℕ) :
    groupCohomology A n ≅ (P.complex.linearYonedaObj k A).homology n :=
  (projectiveResolutionNatIso P n).app A

@[reassoc]
lemma projectiveResolutionIso_naturality
    (P : ProjectiveResolution (Rep.trivial k G k)) (f : A ⟶ B) (n : ℕ) :
    map (MonoidHom.id G) f n ≫ (projectiveResolutionIso P B n).hom =
      (projectiveResolutionIso P A n).hom ≫
        HomologicalComplex.homologyMap (ChainComplex.linearYonedaCoefficientMap k P.complex f) n :=
  (projectiveResolutionNatIso P n).hom.naturality f

@[reassoc]
lemma projectiveResolutionIso_inv_naturality
    (P : ProjectiveResolution (Rep.trivial k G k)) (f : A ⟶ B) (n : ℕ) :
    (projectiveResolutionIso P A n).inv ≫ map (MonoidHom.id G) f n =
      HomologicalComplex.homologyMap (ChainComplex.linearYonedaCoefficientMap k P.complex f) n ≫
        (projectiveResolutionIso P B n).inv :=
  ((projectiveResolutionNatIso P n).inv.naturality f).symm

/-- An actual Hom cocycle projects to native group cohomology through the earned comparison. -/
def projectiveClassProjection
    (P : ProjectiveResolution (Rep.trivial k G k)) (A : Rep k G) (n : ℕ) :
    (P.complex.linearYonedaObj k A).cycles n ⟶ groupCohomology A n :=
  (P.complex.linearYonedaObj k A).homologyπ n ≫ (projectiveResolutionIso P A n).inv

/-- Its class square uses the actual native coefficient map in any degree. -/
@[reassoc]
lemma projectiveClassProjection_naturality
    (P : ProjectiveResolution (Rep.trivial k G k)) (f : A ⟶ B) (n : ℕ) :
    projectiveClassProjection P A n ≫ map (MonoidHom.id G) f n =
      HomologicalComplex.cyclesMap (ChainComplex.linearYonedaCoefficientMap k P.complex f) n ≫
        projectiveClassProjection P B n := by
  dsimp only [projectiveClassProjection]
  rw [Category.assoc, projectiveResolutionIso_inv_naturality,
    ← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc]

instance projectiveClassProjection_epi
    (P : ProjectiveResolution (Rep.trivial k G k)) (A : Rep k G) (n : ℕ) :
    Epi (projectiveClassProjection P A n) := by
  dsimp only [projectiveClassProjection]
  infer_instance

/-- Any augmented identity lift gives the same actual map used by the comparison. -/
lemma projectiveResolutionIso_hom_eq_of_lift
    (P : ProjectiveResolution (Rep.trivial k G k))
    (p : P.complex ⟶ (Rep.barResolution k G).complex)
    (hp : p ≫ (Rep.barResolution k G).π = P.π) (A : Rep k G) (n : ℕ) :
    (projectiveResolutionIso P A n).hom =
      HomologicalComplex.homologyMap (inhomogeneousCochainsIso A).hom n ≫
        HomologicalComplex.homologyMap (ChainComplex.linearYonedaPrecomposition k p A) n := by
  have h := ProjectiveResolution.coefficientHomologyMap_eq_of_lifts k P
    (Rep.barResolution k G)
    (ProjectiveResolution.homotopyEquiv P (Rep.barResolution k G)).hom p
    (ProjectiveResolution.homotopyEquiv_hom_π P (Rep.barResolution k G)) hp A n
  change HomologicalComplex.homologyMap (inhomogeneousCochainsIso A).hom n ≫
      HomologicalComplex.homologyMap
        (ChainComplex.linearYonedaPrecomposition k
          (ProjectiveResolution.homotopyEquiv P (Rep.barResolution k G)).hom A) n = _
  rw [h]

end groupCohomology
