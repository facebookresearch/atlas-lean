/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.RingTheory.DifferentialGraded.CoradicalFiltration
public import MathlibExt.RingTheory.DifferentialGraded.TwistingAugmentationFactor
public import MathlibExt.RingTheory.DifferentialGraded.TwistingConilpotentPredicates
public import MathlibExt.Algebra.Homology.ConvSummability

/-!
# Uniform stages and reduced convolution nilpotence

For a coaugmented cochain comonoid, uniform conilpotence consists of honest
reduced-coproduct data and one integer-independent finite stage at which the
iterated reduced coproduct is zero as a morphism. The stage-n equation is
`redComulPowFrom b (n + 1) = 0`, landing in n+2 tensor factors.

A uniform witness supplies reduced-coproduct data, a stage, and elementwise
conilpotence. For a reduced homogeneous cochain satisfying the stated tensor
and augmentation hypotheses, that same stage yields nilpotence of the
left-accumulating convolution power with n+2 factors. The converse from
elementwise conilpotence to a single uniform morphism equality is not asserted.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {C : CochainComplex (ModuleCat R) ℤ}

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

variable [ComonObj C]

/-- Uniform-stage conilpotence for an explicit coaugmentation `η` and a
candidate `Δbar`: the `IsRedComul η Δbar` witness holds and a single canonical
iterate vanishes as a morphism. The `(n + 1)` placement is the existing
`IsInFilt` convention, so `F₀` is the kernel of `Δbar` up to the degree-one
isomorphism. No existence of `Δbar`, converse, or second-consumer claim. -/
def IsUniformlyConilpotent (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) : Prop :=
  IsRedComul η Δbar ∧ ∃ n, redComulPowFrom Δbar (n + 1) = 0

/-- Projection to the reduced-comultiplication witness. -/
theorem IsUniformlyConilpotent.isRedComul
    {η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C}
    {Δbar : C ⟶ HomologicalComplex.tensorObj C C}
    (hU : IsUniformlyConilpotent η Δbar) :
    IsRedComul η Δbar :=
  hU.1

/-- Projection to the uniform stage witness. -/
theorem IsUniformlyConilpotent.exists_stage
    {η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C}
    {Δbar : C ⟶ HomologicalComplex.tensorObj C C}
    (hU : IsUniformlyConilpotent η Δbar) :
    ∃ n, redComulPowFrom Δbar (n + 1) = 0 :=
  hU.2

/-- A uniform stage supplies every elementwise stage witness, hence the
existing elementwise `IsConilpotent`. Forward direction only. -/
theorem IsUniformlyConilpotent.toIsConilpotent
    {η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C}
    {Δbar : C ⟶ HomologicalComplex.tensorObj C C}
    (hU : IsUniformlyConilpotent η Δbar) :
    IsConilpotent η Δbar := by
  obtain ⟨hRed, n, hn⟩ := hU
  refine ⟨hRed, fun i x => ⟨n, ?_⟩⟩
  change ((redComulPowFrom Δbar (n + 1)).f i) x = 0
  rw [hn, HomologicalComplex.zero_f]
  exact LinearMap.mem_ker.mp rfl

variable {A : CochainComplex (ModuleCat R) ℤ} [MonObj A]

/-- A uniform stage yields the global reduced convolution-nilpotence witness
`n + 1` for every reduced cochain satisfying the existing hypotheses of
`reducedConvPow_vanish_of_mem`, proved honestly by cochain extensionality
from the uniform zero map. No bound is ever inferred from elementwise
witnesses. -/
theorem IsUniformlyConilpotent.isReducedConvNilpotent
    {η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C}
    {ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ)}
    {Δbar : C ⟶ HomologicalComplex.tensorObj C C}
    [IsMonHom ε]
    {m : ℤ} {f : HomComplex.Cochain C A m}
    (hU : IsUniformlyConilpotent η Δbar)
    (hf : IsReducedCochain η ε f) :
    IsReducedConvNilpotent f := by
  obtain ⟨hRed, n, hn⟩ := hU
  let _ := ComonObj.instTensorUnit (CochainComplex (ModuleCat R) ℤ)
  let _ : IsComonHom η := hRed.1
  refine ⟨n + 1, ?_⟩
  apply HomComplex.Cochain.ext
  intro r s hrs
  ext x
  have hx : IsInFilt Δbar n r x := by
    change ((redComulPowFrom Δbar (n + 1)).f r) x = 0
    rw [hn, HomologicalComplex.zero_f]
    exact LinearMap.mem_ker.mp rfl
  have hvan := reducedConvPow_vanish_of_mem hRed hf n hrs x hx
  have hzero : (ModuleCat.Hom.hom
      (HomComplex.Cochain.v
        (0 : HomComplex.Cochain C A ((reducedConvPow f (n + 1)).1)) r s hrs)) x = 0 := by
    rw [HomComplex.Cochain.zero_v]
    exact LinearMap.mem_ker.mp rfl
  rw [hzero]
  exact hvan

end CochainComplex
