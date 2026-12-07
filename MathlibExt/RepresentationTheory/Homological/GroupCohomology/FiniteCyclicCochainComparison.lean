/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicCoefficientComparison

/-!
# The actual cochain map underlying the cyclic cohomology comparison

The native bar/projective lift and free-generator evaluation give a natural
map from inhomogeneous cochains to the periodic coefficient complex. Its
homology map is the already-constructed cyclic comparison. This provides an
actual cochain diagram for compatibility with connecting homomorphisms.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace ChainComplex

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear R C]

/-- Precomposition is natural in the coefficient object at the cochain level. -/
def linearYonedaPrecompositionNatTrans {P Q : ChainComplex C ℕ} (p : P ⟶ Q) :
    linearYonedaCoefficientFunctor R Q ⟶ linearYonedaCoefficientFunctor R P where
  app A := linearYonedaPrecomposition R p A
  naturality f := linearYonedaPrecomposition_naturality R p f

end ChainComplex

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g)

/-- The actual native augmented comparison of the cyclic and bar resolutions. -/
abbrev cyclicToBarComparison : (resolution k g hg).complex ⟶ (Rep.barResolution k G).complex :=
  (ProjectiveResolution.homotopyEquiv (resolution k g hg) (Rep.barResolution k G)).hom

/-- The actual coefficient-natural cochain comparison, before taking homology. -/
def periodicCochainsComparisonNatTrans :
    groupCohomology.cochainsFunctor k G ⟶ periodicCochainsFunctor (k := k) g :=
  (groupCohomology.inhomogeneousCochainsYonedaNatIso (k := k) (G := G)).hom ≫
    ChainComplex.linearYonedaPrecompositionNatTrans k (cyclicToBarComparison g hg) ≫
      (homResolutionCoefficientNatIso g hg).hom

abbrev periodicCochainsComparison (A : Rep k G) :
    groupCohomology.inhomogeneousCochains A ⟶ moduleCatCochainComplex A g :=
  (periodicCochainsComparisonNatTrans g hg).app A

@[reassoc]
lemma periodicCochainsComparison_naturality {A B : Rep k G} (f : A ⟶ B) :
    groupCohomology.cochainsMap (MonoidHom.id G) f ≫ periodicCochainsComparison g hg B =
      periodicCochainsComparison g hg A ≫ periodicCochainsMap g f :=
  (periodicCochainsComparisonNatTrans g hg).naturality f

/-- Taking homology of the actual cochain comparison gives the earned native cyclic chart. -/
lemma periodicCochainsComparison_homologyMap (A : Rep k G) (n : ℕ) :
    HomologicalComplex.homologyMap (periodicCochainsComparison g hg A) n =
      (periodicCohomologyIso g hg A n).hom := by
  change HomologicalComplex.homologyMap
      ((groupCohomology.inhomogeneousCochainsIso A).hom ≫
        ChainComplex.linearYonedaPrecomposition k (cyclicToBarComparison g hg) A ≫
          (homResolutionIso A g hg).hom) n =
    HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso A).hom n ≫
      HomologicalComplex.homologyMap
        (ChainComplex.linearYonedaPrecomposition k (cyclicToBarComparison g hg) A) n ≫
          HomologicalComplex.homologyMap (homResolutionIso A g hg).hom n
  simp only [HomologicalComplex.homologyMap_comp]

/-- The actual map is a quasi-isomorphism because its homology maps are the constructed isomorphisms. -/
instance periodicCochainsComparison_quasiIso (A : Rep k G) :
    QuasiIso (periodicCochainsComparison g hg A) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, periodicCochainsComparison_homologyMap]
  infer_instance

end Rep.FiniteCyclicGroup
