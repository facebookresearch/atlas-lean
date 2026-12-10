/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.ExactResolutionDerivedComparison
public import MathlibExt.Algebra.Homology.CartanEilenberg.PairInjectiveInt

/-!
# Derived zeroth cycles computed by the actual pair resolution

The original strict pair resolution computes the ordinary right-derived
functors of zeroth cycles on nonnegative module cochains over a field.
The target is homology of the original alternating-differential complex,
and its naturality is the actual original component map. This is a
specific coefficient-functor comparison; no general hyper-derived or
derived-category comparison is asserted.
-/

@[expose] public noncomputable section

universe uR uM

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

variable {k : Type uR} [Field k]

/-- Ordinary derived zeroth cycles are naturally computed by the actual
signed complex, through the original pair resolution and term charts. -/
def pairDerivedZeroCyclesIso (n : ℕ) :
    letI : HasInjectiveResolutions (CochainComplex (ModuleCat.{uM} k) ℕ) :=
      (pairExactInjectiveResolutionFunctor (k := k)).hasInjectiveResolutions
    letI := zeroCyclesFunctor_additive (R := k)
    (zeroCyclesFunctor (R := k)).rightDerived n ≅
      alternatingDifferentialFunctor (R := k) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{uM} k) (ComplexShape.up ℕ) n := by
  letI : HasInjectiveResolutions (CochainComplex (ModuleCat.{uM} k) ℕ) :=
    (pairExactInjectiveResolutionFunctor (k := k)).hasInjectiveResolutions
  letI := zeroCyclesFunctor_additive (R := k)
  exact (pairExactInjectiveResolutionFunctor (k := k)).rightDerivedNatIso
      (zeroCyclesFunctor (R := k)) n ≪≫
    (Functor.associator (pairResolutionFunctor (R := k))
      ((zeroCyclesFunctor (R := k)).mapHomologicalComplex (ComplexShape.up ℕ))
      (HomologicalComplex.homologyFunctor (ModuleCat.{uM} k) (ComplexShape.up ℕ) n)).symm ≪≫
    isoWhiskerRight (zeroCyclesPairResolutionNatIso (R := k))
      (HomologicalComplex.homologyFunctor (ModuleCat.{uM} k) (ComplexShape.up ℕ) n)

/-- Naturality retains the original cochain map on the signed complex,
including nonidentity and noninvertible coefficient maps. -/
@[reassoc]
theorem pairDerivedZeroCyclesIso_naturality (n : ℕ)
    {V W : CochainComplex (ModuleCat.{uM} k) ℕ} (f : V ⟶ W) :
    letI : HasInjectiveResolutions (CochainComplex (ModuleCat.{uM} k) ℕ) :=
      (pairExactInjectiveResolutionFunctor (k := k)).hasInjectiveResolutions
    letI := zeroCyclesFunctor_additive (R := k)
    ((zeroCyclesFunctor (R := k)).rightDerived n).map f ≫
        (pairDerivedZeroCyclesIso (k := k) n).hom.app W =
      (pairDerivedZeroCyclesIso (k := k) n).hom.app V ≫
        homologyMap ((alternatingDifferentialFunctor (R := k)).map f) n := by
  letI : HasInjectiveResolutions (CochainComplex (ModuleCat.{uM} k) ℕ) :=
    (pairExactInjectiveResolutionFunctor (k := k)).hasInjectiveResolutions
  letI := zeroCyclesFunctor_additive (R := k)
  exact (pairDerivedZeroCyclesIso (k := k) n).hom.naturality f

/-- The actual derived map is the original signed-complex homology map
conjugated by the constructed comparison, rather than an equality of types. -/
theorem pairDerivedZeroCycles_map_eq (n : ℕ)
    {V W : CochainComplex (ModuleCat.{uM} k) ℕ} (f : V ⟶ W) :
    letI : HasInjectiveResolutions (CochainComplex (ModuleCat.{uM} k) ℕ) :=
      (pairExactInjectiveResolutionFunctor (k := k)).hasInjectiveResolutions
    letI := zeroCyclesFunctor_additive (R := k)
    ((zeroCyclesFunctor (R := k)).rightDerived n).map f =
      (pairDerivedZeroCyclesIso (k := k) n).hom.app V ≫
        homologyMap ((alternatingDifferentialFunctor (R := k)).map f) n ≫
        (pairDerivedZeroCyclesIso (k := k) n).inv.app W := by
  letI : HasInjectiveResolutions (CochainComplex (ModuleCat.{uM} k) ℕ) :=
    (pairExactInjectiveResolutionFunctor (k := k)).hasInjectiveResolutions
  letI := zeroCyclesFunctor_additive (R := k)
  apply (cancel_mono ((pairDerivedZeroCyclesIso (k := k) n).app W).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact pairDerivedZeroCyclesIso_naturality n f

end CochainComplex
