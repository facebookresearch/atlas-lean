/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainComplex.PairCoefficientBicomplex
public import MathlibExt.Algebra.Homology.CartanEilenberg.FunctorialInjectiveInt

/-!
# The actual pair Cartan–Eilenberg resolution of module cochain complexes

The exact strict pair-resolution functor supplies every field of the native
integer Cartan–Eilenberg record for an arbitrary outer cochain complex.
Native zeroth cycles followed by the exact module forgetful functor gives
the actual abelian-group coefficient functor. Its original nonnegative
resolution terms have the earned signed charts of the pair construction.
No CE witness, projectivity certificate or infinity comparison is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uR uM

namespace CochainComplex

variable {k : Type uR} [Field k]

/-- The actual exact pair-resolution data, assembled from the original
strict functor, natural unit and earned injectivity/quasi-isomorphism proofs. -/
def pairExactInjectiveResolutionFunctor :
    ExactInjectiveResolutionFunctor (CochainComplex (ModuleCat.{uM} k) ℕ) where
  J := pairResolutionFunctor
  additive := pairResolutionFunctor_additive
  preservesHomology := pairResolutionFunctor_preservesHomology
  unit := pairResolutionFunctorUnit
  injective V p := injectivePairComplex_injective_over_field (successorIterate V p)
  quasiIso V := pairResolutionUnit_quasiIso V

/-- Enough injectives of this actual source category are earned from
the original field pair complex and graph monomorphism. -/
theorem pairModuleCochain_enoughInjectives :
    EnoughInjectives (CochainComplex (ModuleCat.{uM} k) ℕ) where
  presentation V := ⟨
    { J := injectivePairComplex V
      injective := injectivePairComplex_injective_over_field V
      f := injectivePairComplexInclusion V
      mono := injectivePairComplexInclusion_mono V }⟩

/-- The actual native integer CE record of the given outer complex,
constructed through the generic exact-resolution constructor. -/
def pairCartanEilenbergInt
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} k) ℕ) ℤ) :
    InjectiveCartanEilenbergResolutionInt A :=
  (pairExactInjectiveResolutionFunctor (k := k)).cartanEilenberg A

/-- The actual coefficient functor into abelian groups. -/
def zeroCyclesAbFunctor : CochainComplex (ModuleCat.{uM} k) ℕ ⥤ Ab.{uM} :=
  zeroCyclesFunctor ⋙ forget₂ (ModuleCat.{uM} k) Ab.{uM}

instance zeroCyclesAbFunctor_additive : (zeroCyclesAbFunctor (k := k)).Additive := by
  letI : (zeroCyclesFunctor (R := k) :
      CochainComplex (ModuleCat.{uM} k) ℕ ⥤ ModuleCat.{uM} k).Additive :=
    zeroCyclesFunctor_additive
  dsimp only [zeroCyclesAbFunctor]
  infer_instance

/-- Left exactness of the original coefficient functor is earned from
the native cycles adjunction and exact module forgetful functor. -/
theorem zeroCyclesAbFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (zeroCyclesAbFunctor (k := k) :
      CochainComplex (ModuleCat.{uM} k) ℕ ⥤ Ab.{uM}) := by
  letI : PreservesFiniteLimits (zeroCyclesFunctor (R := k) :
      CochainComplex (ModuleCat.{uM} k) ℕ ⥤ ModuleCat.{uM} k) :=
    zeroCyclesFunctor_preservesFiniteLimits
  dsimp only [zeroCyclesAbFunctor]
  infer_instance

/-- The actual unflipped coefficient bicomplex of this genuine CE record. -/
def pairZeroCyclesCEBicomplex
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} k) ℕ) ℤ) :
    HomologicalComplex₂ Ab.{uM}ᵒᵖ (.down ℤ) (.down ℤ) :=
  (zeroCyclesAbFunctor (k := k)).op.mapBicomplexInt (pairCartanEilenbergInt A).bicomplex

instance pairZeroCyclesCEBicomplex_hasTotal
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} k) ℕ) ℤ) :
    (pairZeroCyclesCEBicomplex A).HasTotal (.down ℤ) := by
  infer_instance

/-- The actual CE coefficient term is the original module term, through
the native constructor's term chart and the earned pair/cycles comparison. -/
def pairZeroCyclesCETermIso
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} k) ℕ) ℤ) (q : ℤ) (p : ℕ) :
    Opposite.unop (((pairZeroCyclesCEBicomplex A).X q).X (p : ℤ)) ≅
      (forget₂ (ModuleCat.{uM} k) Ab.{uM}).obj ((A.X q).X p) :=
  (zeroCyclesAbFunctor (k := k)).mapIso
      ((pairExactInjectiveResolutionFunctor (k := k)).cochainTermIso A q p) ≪≫
    (forget₂ (ModuleCat.{uM} k) Ab.{uM}).mapIso (zeroCyclesResolutionTermIso (A.X q) p)

end CochainComplex
