/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.ProjectiveResolutionCoefficients
public import MathlibExt.RepresentationTheory.Homological.FiniteCyclicCoefficientComplex
public import MathlibExt.RepresentationTheory.Homological.FiniteCyclicResolutionCoordinates

/-!
# The coefficient-natural cyclic periodic comparison

The native group-ring projective resolution supplies the comparison with
inhomogeneous group cohomology. Evaluation of a map from the regular
representation at its free generator gives the periodic coefficient complex.
Both steps are natural for every actual coefficient morphism.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable {A B : Rep k G} (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g)

/-- Native free-generator evaluation commutes with actual postcomposition in every degree. -/
@[reassoc]
lemma homResolutionIso_coefficient (f : A ⟶ B) :
    ChainComplex.linearYonedaCoefficientMap k (resolution k g hg).complex f ≫
        (homResolutionIso B g hg).hom =
      (homResolutionIso A g hg).hom ≫ periodicCochainsMap g f := by
  apply HomologicalComplex.Hom.ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro h
  rfl

/-- The already-constructed native Hom chart, with coefficient naturality supplied. -/
def homResolutionCoefficientNatIso :
    ChainComplex.linearYonedaCoefficientFunctor k (resolution k g hg).complex ≅
      periodicCochainsFunctor (k := k) g :=
  NatIso.ofComponents (fun A => homResolutionIso A g hg)
    (fun f => homResolutionIso_coefficient g hg f)

/-- All-degree native group cohomology is computed naturally by the earned periodic resolution. -/
def periodicCohomologyNatIso (n : ℕ) :
    groupCohomology.functor k G n ≅
      periodicCochainsFunctor (k := k) g ⋙
        HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n :=
  groupCohomology.projectiveResolutionNatIso (resolution k g hg) n ≪≫
    isoWhiskerRight (homResolutionCoefficientNatIso g hg)
      (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n)

/-- The actual periodic cohomology chart, obtained without an output comparison premise. -/
abbrev periodicCohomologyIso (A : Rep k G) (n : ℕ) :
    groupCohomology A n ≅ (moduleCatCochainComplex A g).homology n :=
  (periodicCohomologyNatIso g hg n).app A

@[reassoc]
lemma periodicCohomologyIso_naturality (f : A ⟶ B) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) f n ≫ (periodicCohomologyIso g hg B n).hom =
      (periodicCohomologyIso g hg A n).hom ≫
        HomologicalComplex.homologyMap (periodicCochainsMap g f) n :=
  (periodicCohomologyNatIso g hg n).hom.naturality f

@[reassoc]
lemma periodicCohomologyIso_inv_naturality (f : A ⟶ B) (n : ℕ) :
    (periodicCohomologyIso g hg A n).inv ≫ groupCohomology.map (MonoidHom.id G) f n =
      HomologicalComplex.homologyMap (periodicCochainsMap g f) n ≫
        (periodicCohomologyIso g hg B n).inv :=
  ((periodicCohomologyNatIso g hg n).inv.naturality f).symm

/-- The class map starts with actual periodic cocycles and native homology projection. -/
def periodicClassProjection (A : Rep k G) (n : ℕ) :
    (moduleCatCochainComplex A g).cycles n ⟶ groupCohomology A n :=
  (moduleCatCochainComplex A g).homologyπ n ≫ (periodicCohomologyIso g hg A n).inv

@[reassoc]
lemma periodicClassProjection_naturality (f : A ⟶ B) (n : ℕ) :
    periodicClassProjection g hg A n ≫ groupCohomology.map (MonoidHom.id G) f n =
      HomologicalComplex.cyclesMap (periodicCochainsMap g f) n ≫
        periodicClassProjection g hg B n := by
  dsimp only [periodicClassProjection]
  rw [Category.assoc, periodicCohomologyIso_inv_naturality,
    ← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc]

instance periodicClassProjection_epi (A : Rep k G) (n : ℕ) :
    Epi (periodicClassProjection g hg A n) := by
  dsimp only [periodicClassProjection]
  infer_instance

end Rep.FiniteCyclicGroup
