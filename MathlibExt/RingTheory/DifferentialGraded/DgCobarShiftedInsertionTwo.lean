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

public import MathlibExt.RingTheory.DifferentialGraded.TensorWordShiftedCobar
public import MathlibExt.RingTheory.DifferentialGraded.CoradicalFiltration
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.Monoidal

/-!
# Binary insertion on the desuspended coaugmentation coideal

A specified reduced comultiplication of a coaugmented cochain comonoid gives
a degree-one cochain T → T ⊗ T, where T = Q[-1] is its desuspended coideal.
The component construction transports the original tensor summands of Q
through the shift and multiplies the summand of first degree a by (-1)^a.

The original reduced-comultiplication and tensor-component maps remain
visible in the cochain and summand computation laws.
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

/-- Fixed-shift binary transport for the Cobar insertion: from
`(Q ⊗ Q).X (p + -1)` to `(T ⊗ T).X q` with `p + 1 = q`, where
`Q := coaugCoideal ηC` and `T := shiftedCobarShiftObj ηC = Q⟦-1⟧`. The
`(a, b)`-summand carries the leaf-local sign `(-1)^a` and lands through the
`rfl` shift identification `T.X (a+1) = Q.X ((a+1) + -1)` plus `omega`. -/
noncomputable def cobarShiftedInsertionTransport
    (ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (p q : ℤ) (hpq : p + 1 = q) :
    (HomologicalComplex.tensorObj (coaugCoideal ηC) (coaugCoideal ηC)).X (p + -1) ⟶
      (HomologicalComplex.tensorObj (shiftedCobarShiftObj ηC)
        (shiftedCobarShiftObj ηC)).X q :=
  HomologicalComplex.mapBifunctorDesc (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ) fun a b hab =>
    have hab' : a + b = p + -1 := hab
    a.negOnePow •
      ((((coaugCoideal ηC).XIsoOfEq (by omega : a = (a + 1) + -1)).hom ⊗ₘ
        ((coaugCoideal ηC).XIsoOfEq (by omega : b = (b + 1) + -1)).hom) ≫
        HomologicalComplex.ιTensorObj (shiftedCobarShiftObj ηC)
          (shiftedCobarShiftObj ηC) (a + 1) (b + 1) q (by omega))

/-- Minimal fixed-shift binary Cobar insertion as a degree-one cochain on
`T = shiftedCobarShiftObj ηC`: `redComul` at the unshifted level followed by
the fixed-shift transport. Explicit `(Δbar) (h)`; leaf-local. -/
noncomputable def cobarShiftedInsertionTwoCochain
    (ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (h : IsRedComul ηC Δbar) :
    HomComplex.Cochain
      (shiftedCobarShiftObj ηC)
      (HomologicalComplex.tensorObj (shiftedCobarShiftObj ηC)
        (shiftedCobarShiftObj ηC)) 1 :=
  HomComplex.Cochain.mk fun p q hpq =>
    (redComul ηC Δbar h).f (p + -1) ≫
      cobarShiftedInsertionTransport ηC p q hpq

/-- Binary insertion cochain computation: the degree-`(p, q)` component is
`redComul` followed by the fixed-shift transport. Exact first rewrite for
the binary differential law; keeps explicit `(Δbar) (h)` and the landed
fixed-shift conventions. -/
theorem cobarShiftedInsertionTwoCochain_v
    (ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (h : IsRedComul ηC Δbar) (p q : ℤ) (hpq : p + 1 = q) :
    (cobarShiftedInsertionTwoCochain ηC Δbar h).v p q hpq =
      (redComul ηC Δbar h).f (p + -1) ≫
        cobarShiftedInsertionTransport ηC p q hpq := by
  rfl

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [ComonObj C] in
/-- Per-summand computation for the fixed-shift transport: precomposing with a
`(Q ⊗ Q)`-summand inclusion picks out the explicit signed shifted summand.
This is the usable component lemma; rewrite the main cochain with pinned
`Cochain.mk_v` first to expose `redComul.f ≫ transport`. -/
@[simp]
theorem cobarShiftedInsertionTransport_summand
    (ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (p q : ℤ) (hpq : p + 1 = q)
    (a b : ℤ) (hab : a + b = p + -1) :
    HomologicalComplex.ιTensorObj (coaugCoideal ηC) (coaugCoideal ηC)
        a b (p + -1) hab ≫
      cobarShiftedInsertionTransport ηC p q hpq =
      a.negOnePow •
        ((((coaugCoideal ηC).XIsoOfEq (by omega : a = (a + 1) + -1)).hom ⊗ₘ
          ((coaugCoideal ηC).XIsoOfEq (by omega : b = (b + 1) + -1)).hom) ≫
          HomologicalComplex.ιTensorObj (shiftedCobarShiftObj ηC)
            (shiftedCobarShiftObj ηC) (a + 1) (b + 1) q (by omega)) := by
  unfold cobarShiftedInsertionTransport
  have habπ : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) ⟨a, b⟩ = p + -1 := hab
  change HomologicalComplex.ιMapBifunctor _ _ _ _ _ _ _ habπ ≫ _ = _
  exact HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

end CochainComplex
