/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.PairInjectiveInt
public import MathlibExt.Algebra.Homology.CartanEilenberg.FunctorialInjectiveExtension
public import MathlibExt.Algebra.Homology.Embedding.MapComplexExtension

/-!
# The genuine pair CE coefficient bicomplex

The generic CE constructor supplies the actual original twelve-field
resolution record. Its native structural extension isomorphism, followed
by the zero-preserving cycles/extension comparison, identifies the actual
coefficient cochain bicomplex with the original strict pair coefficient
bicomplex. Forgetting coefficients and dualizing both original directions
then gives an actual unflipped bicomplex isomorphism on the original
product-total grid. No total, homology or infinity isomorphism is a premise.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uR uM

namespace CochainComplex

variable {k : Type uR} [Field k]

private theorem nativeUpEmbedding_eq :
    ComplexShape.embeddingDownNatToInt.op = ComplexShape.embeddingUpNat := rfl

/-- Applying native zeroth cycles to the genuine CE cochain bicomplex
gives exactly the original strict pair coefficient bicomplex. The
comparison is earned from the structural CE extension and its actual
zero-preserving coefficient maps. -/
def pairZeroCyclesCochainBicomplexIso
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} k) ℕ) ℤ) :
    (((zeroCyclesFunctor (R := k)).mapHomologicalComplex (.up ℤ)).
        mapHomologicalComplex (.up ℤ)).obj (pairCartanEilenbergInt A).cochainBicomplex ≅
      pairCoefficientIntBicomplex A := by
  let C := CochainComplex (ModuleCat.{uM} k) ℕ
  let F : C ⥤ ModuleCat.{uM} k := zeroCyclesFunctor
  letI : F.Additive := zeroCyclesFunctor_additive
  let D := pairExactInjectiveResolutionFunctor (k := k)
  let e := ComplexShape.embeddingDownNatToInt.op
  let map₂ := (F.mapHomologicalComplex (.up ℤ)).mapHomologicalComplex (.up ℤ)
  let θ₁ := map₂.mapIso (D.cochainBicomplexExtensionIso A)
  let θ₂ := ((F.mapComplexExtensionNatIso e).mapHomologicalComplex (.up ℤ)).app
    ((D.J.mapHomologicalComplex (.up ℤ)).obj A)
  let θ₃ := ((e.extendFunctor (ModuleCat.{uM} k)).mapHomologicalComplex (.up ℤ)).mapIso
    ((Functor.mapHomologicalComplexCompIso (F := D.J)
      (G := F.mapHomologicalComplex (.up ℕ)) (H := D.J ⋙ F.mapHomologicalComplex (.up ℕ))
      (Iso.refl _) (.up ℤ)).app A)
  change map₂.obj (D.cartanEilenberg A).cochainBicomplex ≅
    ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{uM} k)).
      mapHomologicalComplex (.up ℤ)).obj (pairCoefficientDoubleComplex A)
  rw [← nativeUpEmbedding_eq]
  exact θ₁ ≪≫ θ₂ ≪≫ θ₃

/-- The actual abelian-group coefficient cochain bicomplex agrees with
the same original strict pair construction followed by the exact native
module forgetful functor. -/
def pairZeroCyclesAbCochainBicomplexIso
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} k) ℕ) ℤ) :
    (((zeroCyclesAbFunctor (k := k)).mapHomologicalComplex (.up ℤ)).
        mapHomologicalComplex (.up ℤ)).obj (pairCartanEilenbergInt A).cochainBicomplex ≅
      ((((forget₂ (ModuleCat.{uM} k) Ab.{uM}).mapHomologicalComplex (.up ℤ)).
        mapHomologicalComplex (.up ℤ)).obj (pairCoefficientIntBicomplex A)) := by
  let F : CochainComplex (ModuleCat.{uM} k) ℕ ⥤ ModuleCat.{uM} k := zeroCyclesFunctor
  letI : F.Additive := zeroCyclesFunctor_additive
  let G := forget₂ (ModuleCat.{uM} k) Ab.{uM}
  let α := Functor.mapHomologicalComplexCompIso (F := F) (G := G)
    (H := zeroCyclesAbFunctor (k := k)) (Iso.refl _) (.up ℤ)
  let θ₀ := (α.mapHomologicalComplex (.up ℤ)).symm.app
    (pairCartanEilenbergInt A).cochainBicomplex
  let θ₁ := ((G.mapHomologicalComplex (.up ℤ)).mapHomologicalComplex (.up ℤ)).mapIso
    (pairZeroCyclesCochainBicomplexIso A)
  exact θ₀ ≪≫ θ₁

private abbrev dualCoefficientBicomplex
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} k) ℕ) ℤ) :=
  ((HomologicalComplex.opFunctor Ab.{uM} (.up ℤ)).mapHomologicalComplex (.down ℤ)).obj
    (((((zeroCyclesAbFunctor (k := k)).mapHomologicalComplex (.up ℤ)).
      mapHomologicalComplex (.up ℤ)).obj (pairCartanEilenbergInt A).cochainBicomplex).op)

/-- Dualizing the actual mapped CE cochain bicomplex gives the actual
unflipped original mapped opposite CE bicomplex. This comparison retains
every original cell and map; it merely undoes the native two unop functors. -/
def pairZeroCyclesCEBicomplexDualIso
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} k) ℕ) ℤ) :
    pairZeroCyclesCEBicomplex A ≅ dualCoefficientBicomplex A :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => HomologicalComplex.Hom.isoOfComponents (fun p => Iso.refl _) (by
      intro p p' _
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      rfl)) (by
        intro q q' _
        ext p
        simp only [Iso.refl_hom, HomologicalComplex.comp_f, Category.id_comp, Category.comp_id]
        rfl)

/-- The actual genuine CE coefficient bicomplex and the original raw
pair coefficient bicomplex are isomorphic on the same unflipped product
grid. The isomorphism is constructed by the actual native extension,
coefficient, forgetful and opposite functors. -/
def pairZeroCyclesCECoefficientBicomplexIso
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} k) ℕ) ℤ) :
    pairZeroCyclesCEBicomplex A ≅ pairCoefficientProductBicomplex A :=
  pairZeroCyclesCEBicomplexDualIso A ≪≫
    ((HomologicalComplex.opFunctor Ab.{uM} (.up ℤ)).mapHomologicalComplex (.down ℤ)).mapIso
      ((HomologicalComplex.opFunctor (CochainComplex Ab.{uM} ℤ) (.up ℤ)).mapIso
        (pairZeroCyclesAbCochainBicomplexIso A).symm.op)

/-- The same actual genuine CE bicomplex has the original earned
alternating coefficient differential, with both original degree labels
and original signs retained. No convergence hypothesis enters the comparison. -/
def pairZeroCyclesCEAlternatingBicomplexIso
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} k) ℕ) ℤ) :
    pairZeroCyclesCEBicomplex A ≅ alternatingProductBicomplex A :=
  pairZeroCyclesCECoefficientBicomplexIso A ≪≫ pairCoefficientProductBicomplexIso A

end CochainComplex
