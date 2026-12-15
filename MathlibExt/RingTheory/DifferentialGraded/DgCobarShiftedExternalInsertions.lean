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
public import MathlibExt.RingTheory.DifferentialGraded.DgCobarShiftedInsertionTwo
public import MathlibExt.RingTheory.DifferentialGraded.TensorPowers
public import MathlibExt.Algebra.Homology.TensorCochainCoherence
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.Monoidal

/-!
# Adjacent insertion in tensor words

The binary degree-one insertion on a desuspended coaugmentation coideal
extends to a word of length k+1+m. The original tensor-power splitting,
identities on the outer blocks and binary insertion give the middle map;
reassembly gives the word of length k+2+m. The component formula preserves
the binary shift sign and the positional sign supplied by cochain tensoring.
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

/-- Binary insertion transported to finite powers: `pow 1 ⟶ pow 2` as a degree-one
cochain, via unitors and the landed binary cochain. Leaf-local only. -/
noncomputable def cobarShiftedInsertionTwoPow
    (ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (h : IsRedComul ηC Δbar) :
    HomComplex.Cochain
      (tensorPowObj (shiftedCobarShiftObj ηC) 1)
      (tensorPowObj (shiftedCobarShiftObj ηC) 2) 1 :=
  let toT : tensorPowObj (shiftedCobarShiftObj ηC) 1 ⟶
      shiftedCobarShiftObj ηC :=
    (HomologicalComplex.leftUnitor (shiftedCobarShiftObj ηC)).hom
  let fromTT : HomologicalComplex.tensorObj (shiftedCobarShiftObj ηC)
      (shiftedCobarShiftObj ηC) ⟶
      tensorPowObj (shiftedCobarShiftObj ηC) 2 :=
    HomologicalComplex.tensorHom
      (HomologicalComplex.leftUnitor (shiftedCobarShiftObj ηC)).inv (𝟙 _)
  ((HomComplex.Cochain.ofHom toT).comp
    (cobarShiftedInsertionTwoCochain ηC Δbar h) (zero_add 1)).comp
    (HomComplex.Cochain.ofHom fromTT) (add_zero 1)

/-- Source splitting hom for one adjacent position: `pow (k + 1 + m)` isolates
the middle singleton via `tensorPowObj_add`. No new infrastructure. -/
noncomputable def cobarShiftedAdjacentSplit
    (ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C) (k m : ℕ) :
    tensorPowObj (shiftedCobarShiftObj ηC) (k + 1 + m) ⟶
      HomologicalComplex.tensorObj (tensorPowObj (shiftedCobarShiftObj ηC) k)
        (HomologicalComplex.tensorObj (tensorPowObj (shiftedCobarShiftObj ηC) 1)
          (tensorPowObj (shiftedCobarShiftObj ηC) m)) :=
  let T := shiftedCobarShiftObj ηC
  let srcEq : k + 1 + m = k + (1 + m) := Nat.add_assoc k 1 m
  (eqToIso (congrArg (tensorPowObj T) srcEq)).hom ≫
    (tensorPowObj_add T k (1 + m)).hom ≫
    HomologicalComplex.tensorHom (𝟙 _)
      (tensorPowObj_add T 1 m).hom

/-- Target reassembly hom: the expanded middle `pow 2` returns to
`pow (k + 2 + m)`. No new infrastructure. -/
noncomputable def cobarShiftedAdjacentReassemble
    (ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C) (k m : ℕ) :
    HomologicalComplex.tensorObj (tensorPowObj (shiftedCobarShiftObj ηC) k)
        (HomologicalComplex.tensorObj (tensorPowObj (shiftedCobarShiftObj ηC) 2)
          (tensorPowObj (shiftedCobarShiftObj ηC) m)) ⟶
      tensorPowObj (shiftedCobarShiftObj ηC) (k + 2 + m) :=
  let T := shiftedCobarShiftObj ηC
  let tgtEq : k + 2 + m = k + (2 + m) := Nat.add_assoc k 2 m
  HomologicalComplex.tensorHom (𝟙 _)
      (tensorPowObj_add T 2 m).inv ≫
    (tensorPowObj_add T k (2 + m)).inv ≫
    (eqToIso (congrArg (tensorPowObj T) tgtEq.symm)).hom

/-- Middle tensor cochain: identities around the transported binary insertion.
Uses only the landed `Cochain.tensor` with `ofHom` identities. -/
noncomputable def cobarShiftedAdjacentMiddle
    (ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (h : IsRedComul ηC Δbar) (k m : ℕ) :
    HomComplex.Cochain
      (HomologicalComplex.tensorObj (tensorPowObj (shiftedCobarShiftObj ηC) k)
        (HomologicalComplex.tensorObj (tensorPowObj (shiftedCobarShiftObj ηC) 1)
          (tensorPowObj (shiftedCobarShiftObj ηC) m)))
      (HomologicalComplex.tensorObj (tensorPowObj (shiftedCobarShiftObj ηC) k)
        (HomologicalComplex.tensorObj (tensorPowObj (shiftedCobarShiftObj ηC) 2)
          (tensorPowObj (shiftedCobarShiftObj ηC) m)))
      (0 + (1 + 0)) :=
  HomComplex.Cochain.tensor
    (HomComplex.Cochain.ofHom (𝟙 _))
    (HomComplex.Cochain.tensor
      (cobarShiftedInsertionTwoPow ηC Δbar h)
      (HomComplex.Cochain.ofHom (𝟙 _)))

/-- Smallest adjacent insertion: expand the middle singleton of a
`(k + 1 + m)`-word to a `(k + 2 + m)`-word. Splits with `tensorPowObj_add`,
applies the landed binary cochain in the middle via `Cochain.tensor`, and
reassembles. Explicit `(Δbar) (h)`; leaf-local. -/
noncomputable def cobarShiftedAdjacentInsertion
    (ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (h : IsRedComul ηC Δbar) (k m : ℕ) :
    HomComplex.Cochain
      (tensorPowObj (shiftedCobarShiftObj ηC) (k + 1 + m))
      (tensorPowObj (shiftedCobarShiftObj ηC) (k + 2 + m)) 1 :=
  ((HomComplex.Cochain.ofHom (cobarShiftedAdjacentSplit ηC k m)).comp
    (cobarShiftedAdjacentMiddle ηC Δbar h k m)
    (show (0 : ℤ) + (0 + (1 + 0)) = 1 by omega)).comp
    (HomComplex.Cochain.ofHom (cobarShiftedAdjacentReassemble ηC k m))
    (add_zero 1)

/-- Usable computation: the adjacent insertion is the split/tensor/reassemble
composite. Consumers rewrite with this, then use `Cochain.comp_v`,
`Cochain.tensor_v`, and the binary summand lemma. -/
@[simp]
theorem cobarShiftedAdjacentInsertion_as_comp
    (ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (h : IsRedComul ηC Δbar) (k m : ℕ) :
    cobarShiftedAdjacentInsertion ηC Δbar h k m =
      ((HomComplex.Cochain.ofHom (cobarShiftedAdjacentSplit ηC k m)).comp
        (cobarShiftedAdjacentMiddle ηC Δbar h k m)
        (show (0 : ℤ) + (0 + (1 + 0)) = 1 by omega)).comp
        (HomComplex.Cochain.ofHom (cobarShiftedAdjacentReassemble ηC k m))
        (add_zero 1) := rfl

end CochainComplex
