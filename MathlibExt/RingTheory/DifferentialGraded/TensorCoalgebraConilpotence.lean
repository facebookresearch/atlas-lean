/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RingTheory.DifferentialGraded.TensorCoalgebra
public import MathlibExt.RingTheory.DifferentialGraded.TensorPowers
public import MathlibExt.RingTheory.DifferentialGraded.CoradicalFiltration
import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# Elementwise conilpotence of the tensor coalgebra

For `V : CochainComplex (ModuleCat R) ℤ`, the tensor coalgebra carrier
`T(V) = ∐ₙ V^⊗n` with its length-zero coaugmentation is elementwise
conilpotent: every homogeneous element dies at some finite coradical stage.
This is the coalgebra-side fact consumed by the restricted Bar–Cobar domain:
the shifted-Bar total complex shares its graded object and structure maps
with this carrier, so conilpotence transports across the total differential.

## Construction

* `tensorCoalgebraCoaug`: length-zero coaugmentation `𝟙_ ⟶ T(V)`.
* `tensorCoalgebraCoaug_isComonHom`: it is a comonoid morphism.
* `tensorCoalgebraCoaug_map`: carrier coaugmentation naturality; at
  degree zero `tensorPowMap` is the identity and both unit isos agree.
* `tensorCoalgebraRedComul`: reduced comultiplication `Δ - L - R + U`.
* `tensorCoalgebra_isRedComul`: the `IsRedComul` witness.

## Stage analysis

Reduced deconcatenation strictly refines word length: the left-unit leg
dies because the coaugmentation lands in length zero (killed by every
positive iterate), the unit leg dies on positive lengths by the counit
computation, and the right-unit leg matches the last deconcatenation split.
`tensorCoalgebraIncl_redComulPowFrom` packages the resulting stage induction:
every length-`m` inclusion with `m ≤ t` is killed by the `(t+1)`-st iterate.

## Finite support

`tensorCoalgebraCarrier_X_eq_finset_sum`: every degree component of an
element of the carrier is a finite linear combination of summand
inclusions, by transport along the evaluation-at-`i` coproduct iso
(`PreservesCoproduct.iso` of `HomologicalComplex.eval`) and the ModuleCat
coproduct-DirectSum iso (`ModuleCat.coprodIsoDirectSum` plus
`DirectSum.sum_support_of`). No uniform bound is claimed or needed.

## Main result

* `tensorCoalgebra_isConilpotent`: `IsConilpotent` for the tensor coalgebra.

## Nonclaims

* No uniform bound: words of unbounded length occur, so no single iterate
  vanishes as a morphism. The uniform/non-uniform distinction is exactly why
  the restricted domain uses elementwise exhaustion.
* No cofree universal property: only the conilpotence side is proved here.
* No total-differential content: transport to `barShiftedTotalComplex` lives
  in the restricted-closure leaf.

## Import justification

`TensorCoalgebra` supplies the carrier, deconcat/counit, their simp
computation laws, `deconcatComponent_zero`, and the `ComonObj` instance.
`TensorPowers` supplies `tensorPowObj_add` with its zero laws.
`CoradicalFiltration` supplies `IsRedComul`, `redComulPowFrom` with its
computation lemmas, `IsInFilt`, and `IsConilpotent`. All three are used below.
`Mathlib.Algebra.Category.ModuleCat.Products` (private import, proof-only)
supplies `ModuleCat.coprodIsoDirectSum` for the finite-support transport.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]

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

/-- Length-zero coaugmentation into the tensor coalgebra carrier. -/
noncomputable def tensorCoalgebraCoaug (V : CochainComplex (ModuleCat R) ℤ) :
    𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ tensorCoalgebraCarrier V :=
  (tensorCoalgebraUnitIso V).inv ≫ tensorCoalgebraIncl V 0

set_option linter.style.haveILetI false in
/-- The length-zero coaugmentation is a comonoid morphism. Counit
preservation is the degree-zero counit computation; comultiplication
preservation identifies the unique `(0,0)` split with the tensor-unit
comultiplication up to the unitors on `𝟙_`. -/
theorem tensorCoalgebraCoaug_isComonHom (V : CochainComplex (ModuleCat R) ℤ) :
    letI := ComonObj.instTensorUnit (CochainComplex (ModuleCat R) ℤ)
    IsComonHom (tensorCoalgebraCoaug V) := by
  letI := ComonObj.instTensorUnit (CochainComplex (ModuleCat R) ℤ)
  refine ⟨?_, ?_⟩
  · change ((tensorCoalgebraUnitIso V).inv ≫ tensorCoalgebraIncl V 0) ≫
      tensorCoalgebraCounit V = 𝟙 _
    rw [Category.assoc, tensorCoalgebraIncl_counit]
    exact (tensorCoalgebraUnitIso V).inv_hom_id
  · change ((tensorCoalgebraUnitIso V).inv ≫ tensorCoalgebraIncl V 0) ≫
        tensorCoalgebraDeconcat V =
      (HomologicalComplex.leftUnitor (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
        HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
          (tensorCoalgebraCoaug V)
    have hcore : (tensorCoalgebraUnitIso V).inv ≫
          (tensorPowObj_add V 0 0).hom =
        (HomologicalComplex.leftUnitor
          (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
          HomologicalComplex.tensorHom (tensorCoalgebraUnitIso V).inv
            (tensorCoalgebraUnitIso V).inv := by
      change (tensorCoalgebraUnitIso V).inv ≫
          ((eqToIso (congrArg (tensorPowObj V) (Nat.add_zero 0))).hom ≫
            (HomologicalComplex.rightUnitor (tensorPowObj V 0)).symm.hom) =
        (HomologicalComplex.leftUnitor
          (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
          HomologicalComplex.tensorHom (tensorCoalgebraUnitIso V).inv
            (tensorCoalgebraUnitIso V).inv
      have hU : (tensorCoalgebraUnitIso V).inv ≫
            (eqToIso (congrArg (tensorPowObj V) (Nat.add_zero 0))).hom =
          𝟙 _ := by
        have e1 : (tensorCoalgebraUnitIso V).inv =
            eqToHom (show (𝟙_ (CochainComplex (ModuleCat R) ℤ)) =
              tensorPowObj V 0 from rfl) := rfl
        have e2 : (eqToIso (congrArg (tensorPowObj V)
              (Nat.add_zero 0))).hom =
            eqToHom (congrArg (tensorPowObj V) (Nat.add_zero 0)) := rfl
        rw [e1, e2, eqToHom_trans]
        rfl
      have hUnitors : (HomologicalComplex.leftUnitor
            (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv =
          (HomologicalComplex.rightUnitor (tensorPowObj V 0)).symm.hom := by
        have hLU : HomologicalComplex.leftUnitor
              (𝟙_ (CochainComplex (ModuleCat R) ℤ)) =
            MonoidalCategory.leftUnitor _ := rfl
        have hRU : HomologicalComplex.rightUnitor (tensorPowObj V 0) =
            MonoidalCategory.rightUnitor _ := rfl
        rw [hLU, hRU]
        have hUE := MonoidalCategory.unitors_equal
          (C := CochainComplex (ModuleCat R) ℤ)
        have hIso : MonoidalCategory.leftUnitor
              (𝟙_ (CochainComplex (ModuleCat R) ℤ)) =
            MonoidalCategory.rightUnitor (𝟙_ (CochainComplex (ModuleCat R) ℤ)) :=
          Iso.ext hUE
        rw [hIso]
        rfl
      have hid : HomologicalComplex.tensorHom (tensorCoalgebraUnitIso V).inv
            (tensorCoalgebraUnitIso V).inv =
          𝟙 (HomologicalComplex.tensorObj (𝟙_ (CochainComplex (ModuleCat R) ℤ))
            (𝟙_ (CochainComplex (ModuleCat R) ℤ))) := by
        change HomologicalComplex.tensorHom
            (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)))
            (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))) =
          𝟙 (HomologicalComplex.tensorObj (𝟙_ (CochainComplex (ModuleCat R) ℤ))
            (𝟙_ (CochainComplex (ModuleCat R) ℤ)))
        exact MonoidalCategory.id_tensorHom_id (𝟙_ (CochainComplex (ModuleCat R) ℤ))
          (𝟙_ (CochainComplex (ModuleCat R) ℤ))
      have hLHS : (tensorCoalgebraUnitIso V).inv ≫
            ((eqToIso (congrArg (tensorPowObj V) (Nat.add_zero 0))).hom ≫
              (HomologicalComplex.rightUnitor
                (tensorPowObj V 0)).symm.hom) =
          (HomologicalComplex.leftUnitor
            (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv := by
        have step1 : (tensorCoalgebraUnitIso V).inv ≫
                ((eqToIso (congrArg (tensorPowObj V) (Nat.add_zero 0))).hom ≫
                  (HomologicalComplex.rightUnitor
                    (tensorPowObj V 0)).symm.hom) =
              ((tensorCoalgebraUnitIso V).inv ≫
                (eqToIso (congrArg (tensorPowObj V)
                  (Nat.add_zero 0))).hom) ≫
                (HomologicalComplex.rightUnitor
                  (tensorPowObj V 0)).symm.hom :=
          (Category.assoc _ _ _).symm
        have step2 : ((tensorCoalgebraUnitIso V).inv ≫
                (eqToIso (congrArg (tensorPowObj V)
                  (Nat.add_zero 0))).hom) ≫
                (HomologicalComplex.rightUnitor
                  (tensorPowObj V 0)).symm.hom =
              𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)) ≫
                (HomologicalComplex.rightUnitor
                  (tensorPowObj V 0)).symm.hom := by
          simp only [hU]
          rfl
        have step3 : (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)) ≫
                (HomologicalComplex.rightUnitor
                  (tensorPowObj V 0)).symm.hom) =
              (HomologicalComplex.rightUnitor
                (tensorPowObj V 0)).symm.hom :=
          rfl
        exact step1.trans (step2.trans (step3.trans hUnitors.symm))
      have hRHS : (HomologicalComplex.leftUnitor
            (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraUnitIso V).inv
              (tensorCoalgebraUnitIso V).inv =
          (HomologicalComplex.leftUnitor
            (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv := by
        have step1 : (HomologicalComplex.leftUnitor
                (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
                HomologicalComplex.tensorHom (tensorCoalgebraUnitIso V).inv
                  (tensorCoalgebraUnitIso V).inv =
              (HomologicalComplex.leftUnitor
                (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
                𝟙 (HomologicalComplex.tensorObj
                  (𝟙_ (CochainComplex (ModuleCat R) ℤ))
                  (𝟙_ (CochainComplex (ModuleCat R) ℤ))) := by
          simp only [hid]
          rfl
        have step2 : ((HomologicalComplex.leftUnitor
                (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
                𝟙 (HomologicalComplex.tensorObj
                  (𝟙_ (CochainComplex (ModuleCat R) ℤ))
                  (𝟙_ (CochainComplex (ModuleCat R) ℤ)))) =
              (HomologicalComplex.leftUnitor
                (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv :=
          rfl
        exact step1.trans step2
      exact hLHS.trans hRHS.symm
    have hdec : tensorCoalgebraIncl V 0 ≫ tensorCoalgebraDeconcat V =
        (tensorPowObj_add V 0 0).hom ≫
          HomologicalComplex.tensorHom (tensorCoalgebraIncl V 0)
            (tensorCoalgebraIncl V 0) := by
      rw [tensorCoalgebraIncl_deconcat]
      exact deconcatComponent_zero V
    unfold tensorCoalgebraCoaug
    rw [Category.assoc, hdec,
      ← HomologicalComplex.tensorHom_comp_tensorHom, ← Category.assoc,
      ← Category.assoc, hcore]

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- The degree-zero unit iso is the identity: both sides are the tensor
unit definitionally, and the `eqToIso` proof is `rfl`. -/
private theorem tensorCoalgebraUnitIso_inv_eq
    (V : CochainComplex (ModuleCat R) ℤ) :
    (tensorCoalgebraUnitIso V).inv = 𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)) := rfl

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- Carrier coaugmentation naturality: the length-zero inclusion commutes
with the functorial carrier map, since `tensorPowMap` at degree zero is
the identity. -/
theorem tensorCoalgebraCoaug_map {V W : CochainComplex (ModuleCat R) ℤ}
    (f : V ⟶ W) :
    tensorCoalgebraCoaug V ≫ tensorCoalgebraMap f = tensorCoalgebraCoaug W := by
  -- Each step stays well-typed at reducible transparency: the
  -- degree-zero power map is V-typed while the inclusion is W-typed,
  -- so a direct `tensorPowMap_zero`/`id_comp` rewrite produces a goal
  -- `rw` cannot match in.
  have hzW : tensorPowMap f 0 ≫ tensorCoalgebraIncl W 0 =
      tensorCoalgebraIncl W 0 := by
    have hz : tensorPowMap f 0 = 𝟙 (tensorPowObj W 0) := rfl
    rw [hz]
    exact Category.id_comp _
  have eV := tensorCoalgebraUnitIso_inv_eq V
  have eW := tensorCoalgebraUnitIso_inv_eq W
  calc tensorCoalgebraCoaug V ≫ tensorCoalgebraMap f
      = (tensorCoalgebraUnitIso V).inv ≫
          (tensorPowMap f 0 ≫ tensorCoalgebraIncl W 0) := by
        unfold tensorCoalgebraCoaug
        rw [Category.assoc, tensorCoalgebraIncl_map]
    _ = (tensorCoalgebraUnitIso V).inv ≫ tensorCoalgebraIncl W 0 := by
        rw [hzW]
    _ = tensorCoalgebraCoaug W := by
        unfold tensorCoalgebraCoaug
        rw [eV, eW]
        rfl

/-- Reduced comultiplication on the tensor coalgebra: deconcatenation minus
the two unit legs plus the counit-unit correction. -/
noncomputable def tensorCoalgebraRedComul (V : CochainComplex (ModuleCat R) ℤ) :
    tensorCoalgebraCarrier V ⟶
      HomologicalComplex.tensorObj (tensorCoalgebraCarrier V)
        (tensorCoalgebraCarrier V) :=
  tensorCoalgebraDeconcat V -
    ((HomologicalComplex.leftUnitor (tensorCoalgebraCarrier V)).inv ≫
      HomologicalComplex.tensorHom (tensorCoalgebraCoaug V) (𝟙 (tensorCoalgebraCarrier V))) -
    ((HomologicalComplex.rightUnitor (tensorCoalgebraCarrier V)).inv ≫
      HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V)) (tensorCoalgebraCoaug V)) +
    (tensorCoalgebraCounit V ≫
      (HomologicalComplex.leftUnitor (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
      HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
        (tensorCoalgebraCoaug V))

set_option linter.style.haveILetI false in
set_option maxHeartbeats 400000 in
-- The `IsRedComul` counit-leg computations unfold large tensorHom terms;
-- the default heartbeat limit times out on the naturality rewrites.
/-- The reduced comultiplication satisfies `IsRedComul`: the decomposition
holds by construction, the coaugmentation kills it by the comonoid-morphism
laws plus unitor uniqueness on `𝟙_`, and both counit legs vanish by the
counity laws plus unitor naturality. -/
theorem tensorCoalgebra_isRedComul (V : CochainComplex (ModuleCat R) ℤ) :
    IsRedComul (tensorCoalgebraCoaug V) (tensorCoalgebraRedComul V) := by
  letI := ComonObj.instTensorUnit (CochainComplex (ModuleCat R) ℤ)
  have hHom : IsComonHom (tensorCoalgebraCoaug V) :=
    tensorCoalgebraCoaug_isComonHom V
  have hcounit : tensorCoalgebraCoaug V ≫ tensorCoalgebraCounit V =
      𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)) := hHom.hom_counit
  have hcomul : tensorCoalgebraCoaug V ≫ tensorCoalgebraDeconcat V =
      (HomologicalComplex.leftUnitor _).inv ≫
        HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
          (tensorCoalgebraCoaug V) := hHom.hom_comul
  have hUnitors : (HomologicalComplex.leftUnitor
        (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv =
      (HomologicalComplex.rightUnitor
        (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv := by
    have hLU : HomologicalComplex.leftUnitor
          (𝟙_ (CochainComplex (ModuleCat R) ℤ)) =
        MonoidalCategory.leftUnitor _ := rfl
    have hRU : HomologicalComplex.rightUnitor
          (𝟙_ (CochainComplex (ModuleCat R) ℤ)) =
        MonoidalCategory.rightUnitor _ := rfl
    rw [hLU, hRU]
    have hIso : MonoidalCategory.leftUnitor
          (𝟙_ (CochainComplex (ModuleCat R) ℤ)) =
        MonoidalCategory.rightUnitor
          (𝟙_ (CochainComplex (ModuleCat R) ℤ)) :=
      Iso.ext (MonoidalCategory.unitors_equal
        (C := CochainComplex (ModuleCat R) ℤ))
    rw [hIso]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact tensorCoalgebraCoaug_isComonHom V
  · have hdecomp : ComonObj.comul (X := tensorCoalgebraCarrier V) =
        tensorCoalgebraRedComul V +
          ((HomologicalComplex.leftUnitor (tensorCoalgebraCarrier V)).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCoaug V) (𝟙 (tensorCoalgebraCarrier V))) +
          ((HomologicalComplex.rightUnitor (tensorCoalgebraCarrier V)).inv ≫
            HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V)) (tensorCoalgebraCoaug V)) -
          (tensorCoalgebraCounit V ≫
            (HomologicalComplex.leftUnitor (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
              (tensorCoalgebraCoaug V)) := by
      change tensorCoalgebraDeconcat V = _
      unfold tensorCoalgebraRedComul
      abel
    exact hdecomp
  · have hηL : tensorCoalgebraCoaug V ≫
          ((HomologicalComplex.leftUnitor _).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCoaug V) (𝟙 (tensorCoalgebraCarrier V))) =
        (HomologicalComplex.leftUnitor _).inv ≫
          HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
            (tensorCoalgebraCoaug V) := by
      rw [← Category.assoc]
      have hnat : tensorCoalgebraCoaug V ≫
            (HomologicalComplex.leftUnitor _).inv =
          (HomologicalComplex.leftUnitor _).inv ≫
            HomologicalComplex.tensorHom
              (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)))
              (tensorCoalgebraCoaug V) :=
        MonoidalCategory.leftUnitor_inv_naturality _
      rw [hnat, Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    have hηR : tensorCoalgebraCoaug V ≫
          ((HomologicalComplex.rightUnitor (tensorCoalgebraCarrier V)).inv ≫
            HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V)) (tensorCoalgebraCoaug V)) =
        (HomologicalComplex.rightUnitor
          (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
          HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
            (tensorCoalgebraCoaug V) := by
      rw [← Category.assoc]
      have hnat : tensorCoalgebraCoaug V ≫
            (HomologicalComplex.rightUnitor (tensorCoalgebraCarrier V)).inv =
          (HomologicalComplex.rightUnitor
            (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
              (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))) :=
        MonoidalCategory.rightUnitor_inv_naturality (tensorCoalgebraCoaug V)
      rw [hnat, Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp]
    have hηU : tensorCoalgebraCoaug V ≫ (tensorCoalgebraCounit V ≫
          (HomologicalComplex.leftUnitor
            (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
          HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
            (tensorCoalgebraCoaug V)) =
        (HomologicalComplex.leftUnitor
          (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
          HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
            (tensorCoalgebraCoaug V) := by
      rw [← Category.assoc, ← Category.assoc, hcounit, Category.id_comp]
    have hEq : (HomologicalComplex.leftUnitor
            (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
              (tensorCoalgebraCoaug V) =
          (HomologicalComplex.rightUnitor
            (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
              (tensorCoalgebraCoaug V) := by
      rw [hUnitors]
    change tensorCoalgebraCoaug V ≫ tensorCoalgebraRedComul V = 0
    unfold tensorCoalgebraRedComul
    rw [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.comp_sub,
      hcomul, hηL, hηR, hηU, ← hEq]
    abel
  · have hΔε : tensorCoalgebraDeconcat V ≫
          HomologicalComplex.tensorHom (tensorCoalgebraCounit V) (𝟙 (tensorCoalgebraCarrier V)) =
        (HomologicalComplex.leftUnitor _).inv :=
      ComonObj.counit_comul _
    have hLε : ((HomologicalComplex.leftUnitor _).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCoaug V) (𝟙 (tensorCoalgebraCarrier V))) ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCounit V) (𝟙 (tensorCoalgebraCarrier V)) =
        (HomologicalComplex.leftUnitor _).inv := by
      rw [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
        hcounit, Category.id_comp, HomologicalComplex.tensorHom_id_id]
      rfl
    have hRε : ((HomologicalComplex.rightUnitor _).inv ≫
            HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V)) (tensorCoalgebraCoaug V)) ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCounit V) (𝟙 (tensorCoalgebraCarrier V)) =
        (HomologicalComplex.rightUnitor _).inv ≫
          HomologicalComplex.tensorHom (tensorCoalgebraCounit V)
            (tensorCoalgebraCoaug V) := by
      rw [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    have hUε : (tensorCoalgebraCounit V ≫
            (HomologicalComplex.leftUnitor _).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
              (tensorCoalgebraCoaug V)) ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCounit V) (𝟙 (tensorCoalgebraCarrier V)) =
        tensorCoalgebraCounit V ≫
          (HomologicalComplex.leftUnitor _).inv ≫
          HomologicalComplex.tensorHom
            (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)))
            (tensorCoalgebraCoaug V) := by
      rw [Category.assoc, Category.assoc,
        HomologicalComplex.tensorHom_comp_tensorHom, Category.comp_id, hcounit]
    have hRU : (HomologicalComplex.rightUnitor _).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCounit V)
              (tensorCoalgebraCoaug V) =
          tensorCoalgebraCounit V ≫
            (HomologicalComplex.leftUnitor _).inv ≫
            HomologicalComplex.tensorHom
              (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)))
              (tensorCoalgebraCoaug V) := by
      have hfactor : HomologicalComplex.tensorHom (tensorCoalgebraCounit V)
              (tensorCoalgebraCoaug V) =
            HomologicalComplex.tensorHom (tensorCoalgebraCounit V)
              (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))) ≫
              HomologicalComplex.tensorHom (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)))
                (tensorCoalgebraCoaug V) := by
        rw [HomologicalComplex.tensorHom_comp_tensorHom, Category.comp_id,
          Category.id_comp]
      have hnatR : (HomologicalComplex.rightUnitor _).inv ≫
              HomologicalComplex.tensorHom (tensorCoalgebraCounit V)
                (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))) =
            tensorCoalgebraCounit V ≫
              (HomologicalComplex.rightUnitor _).inv :=
        (MonoidalCategory.rightUnitor_inv_naturality _).symm
      rw [hfactor, ← Category.assoc, hnatR, Category.assoc, hUnitors]
    change tensorCoalgebraRedComul V ≫
      HomologicalComplex.tensorHom (tensorCoalgebraCounit V) (𝟙 (tensorCoalgebraCarrier V)) = 0
    unfold tensorCoalgebraRedComul
    rw [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.sub_comp,
      hΔε, hLε, hRε, hUε, ← hRU]
    abel
  · have hΔε : tensorCoalgebraDeconcat V ≫
          HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V)) (tensorCoalgebraCounit V) =
        (HomologicalComplex.rightUnitor (tensorCoalgebraCarrier V)).inv :=
      ComonObj.comul_counit (tensorCoalgebraCarrier V)
    have hRε : ((HomologicalComplex.rightUnitor _).inv ≫
            HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V)) (tensorCoalgebraCoaug V)) ≫
            HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V)) (tensorCoalgebraCounit V) =
        (HomologicalComplex.rightUnitor _).inv := by
      rw [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
        Category.id_comp, hcounit, HomologicalComplex.tensorHom_id_id]
      rfl
    have hLε : ((HomologicalComplex.leftUnitor _).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCoaug V) (𝟙 (tensorCoalgebraCarrier V))) ≫
            HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V)) (tensorCoalgebraCounit V) =
        (HomologicalComplex.leftUnitor _).inv ≫
          HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
            (tensorCoalgebraCounit V) := by
      rw [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp]
    have hUε : (tensorCoalgebraCounit V ≫
            (HomologicalComplex.leftUnitor _).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
              (tensorCoalgebraCoaug V)) ≫
            HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V)) (tensorCoalgebraCounit V) =
        tensorCoalgebraCounit V ≫
          (HomologicalComplex.leftUnitor _).inv ≫
          HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
            (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))) := by
      rw [Category.assoc, Category.assoc,
        HomologicalComplex.tensorHom_comp_tensorHom, Category.comp_id, hcounit]
    have hLU : (HomologicalComplex.leftUnitor _).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
              (tensorCoalgebraCounit V) =
          tensorCoalgebraCounit V ≫
            (HomologicalComplex.leftUnitor _).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
              (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))) := by
      have hfactor : HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
              (tensorCoalgebraCounit V) =
            HomologicalComplex.tensorHom
              (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)))
              (tensorCoalgebraCounit V) ≫
              HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
                (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))) := by
        rw [HomologicalComplex.tensorHom_comp_tensorHom, Category.id_comp,
          Category.comp_id]
      have hnatL : (HomologicalComplex.leftUnitor _).inv ≫
              HomologicalComplex.tensorHom
                (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)))
                (tensorCoalgebraCounit V) =
            tensorCoalgebraCounit V ≫
              (HomologicalComplex.leftUnitor _).inv :=
        (MonoidalCategory.leftUnitor_inv_naturality _).symm
      rw [hfactor, ← Category.assoc, hnatL, Category.assoc]
    change tensorCoalgebraRedComul V ≫
      HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V)) (tensorCoalgebraCounit V) = 0
    unfold tensorCoalgebraRedComul
    rw [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.sub_comp,
      hΔε, hLε, hRε, hUε, ← hLU]
    abel

/-- The right unit leg on the length-`m` inclusion is the last
deconcatenation split. -/
theorem tensorCoalgebraIncl_redLegRight (V : CochainComplex (ModuleCat R) ℤ)
    (m : ℕ) :
    tensorCoalgebraIncl V m ≫
      ((HomologicalComplex.rightUnitor (tensorCoalgebraCarrier V)).inv ≫
        HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V))
          (tensorCoalgebraCoaug V)) =
    splitMap V m ⟨m, Nat.lt_succ_self m⟩ := by
  have step1 : tensorCoalgebraIncl V m ≫
          ((HomologicalComplex.rightUnitor (tensorCoalgebraCarrier V)).inv ≫
            HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V))
              (tensorCoalgebraCoaug V)) =
        (HomologicalComplex.rightUnitor (tensorPowObj V m)).inv ≫
          HomologicalComplex.tensorHom (tensorCoalgebraIncl V m)
            (tensorCoalgebraCoaug V) := by
    have hnat : tensorCoalgebraIncl V m ≫
            (HomologicalComplex.rightUnitor (tensorCoalgebraCarrier V)).inv =
          (HomologicalComplex.rightUnitor (tensorPowObj V m)).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraIncl V m)
              (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))) :=
      MonoidalCategory.rightUnitor_inv_naturality (tensorCoalgebraIncl V m)
    rw [← Category.assoc, hnat, Category.assoc,
      HomologicalComplex.tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
  -- Survivor normalization via `Eq.rec` (same route as `incl_counit_right`):
  -- first the definitional unfolding, then transport `m - m` to `0`.
  have hR1 : m = m + (m - m) := by omega
  have hsplitR : splitMap V m ⟨m, Nat.lt_succ_self m⟩ =
      eqToHom (congrArg (tensorPowObj V) hR1) ≫
        (tensorPowObj_add V m (m - m)).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V m)
          (tensorCoalgebraIncl V (m - m)) := rfl
  have hnn : m - m = 0 := by omega
  have hR1' : m = m + 0 := by omega
  have hsplitR0 : splitMap V m ⟨m, Nat.lt_succ_self m⟩ =
      eqToHom (congrArg (tensorPowObj V) hR1') ≫
        (tensorPowObj_add V m 0).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V m)
          (tensorCoalgebraIncl V 0) :=
    Eq.rec (motive := fun x h => splitMap V m ⟨m, Nat.lt_succ_self m⟩ =
        eqToHom (congrArg (tensorPowObj V)
          (hR1.trans (congrArg (fun y => m + y) h))) ≫
          (tensorPowObj_add V m x).hom ≫
          HomologicalComplex.tensorHom (tensorCoalgebraIncl V m)
            (tensorCoalgebraIncl V x))
      hsplitR hnn
  -- Identify `eqToHom ≫ (add m 0).hom` with the right-unitor inverse
  -- (uniqueness of inverses, as in `incl_counit_right`).
  have h_add := tensorPowObj_add_zero_right V m
  have hE_back' : eqToHom (congrArg (tensorPowObj V) hR1') ≫
          (tensorPowObj_add V m 0).hom =
      (HomologicalComplex.rightUnitor (tensorPowObj V m)).inv := by
    have h1' : eqToHom (congrArg (tensorPowObj V) hR1') ≫
        (tensorPowObj_add V m 0).hom ≫
        (HomologicalComplex.rightUnitor (tensorPowObj V m)).hom = 𝟙 _ := by
      rw [h_add]
      simp
    have hbackR : (HomologicalComplex.rightUnitor (tensorPowObj V m)).inv =
        eqToHom (congrArg (tensorPowObj V) hR1') ≫
          (tensorPowObj_add V m 0).hom := by
      simpa using IsIso.inv_eq_of_inv_hom_id
        (f := (HomologicalComplex.rightUnitor (tensorPowObj V m)).hom)
        (g := eqToHom (congrArg (tensorPowObj V) hR1') ≫
          (tensorPowObj_add V m 0).hom) h1'
    exact hbackR.symm
  -- The coaugmentation leg equals the degree-0 inclusion.
  have hU' : (tensorCoalgebraUnitIso V).inv ≫ tensorCoalgebraIncl V 0 =
      tensorCoalgebraIncl V 0 := by
    have e1 : (tensorCoalgebraUnitIso V).inv =
        𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)) := rfl
    rw [e1]
    exact Category.id_comp _
  have hιη : HomologicalComplex.tensorHom (tensorCoalgebraIncl V m)
          (tensorCoalgebraCoaug V) =
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V m)
          (tensorCoalgebraIncl V 0) := by
    unfold tensorCoalgebraCoaug
    exact congrArg
      (fun x => HomologicalComplex.tensorHom (tensorCoalgebraIncl V m) x) hU'
  rw [step1, hsplitR0, ← Category.assoc, hE_back']
  exact congrArg
    (fun x => (HomologicalComplex.rightUnitor (tensorPowObj V m)).inv ≫ x) hιη

/-- The left unit leg on the length-`m` inclusion is the first
deconcatenation split. -/
theorem tensorCoalgebraIncl_redLegLeft (V : CochainComplex (ModuleCat R) ℤ)
    (m : ℕ) :
    tensorCoalgebraIncl V m ≫
      ((HomologicalComplex.leftUnitor (tensorCoalgebraCarrier V)).inv ≫
        HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
          (𝟙 (tensorCoalgebraCarrier V))) =
    splitMap V m ⟨0, Nat.zero_lt_succ m⟩ := by
  have step1 : tensorCoalgebraIncl V m ≫
          ((HomologicalComplex.leftUnitor (tensorCoalgebraCarrier V)).inv ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
              (𝟙 (tensorCoalgebraCarrier V))) =
        (HomologicalComplex.leftUnitor (tensorPowObj V m)).inv ≫
          HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
            (tensorCoalgebraIncl V m) := by
    have hnat : tensorCoalgebraIncl V m ≫
            (HomologicalComplex.leftUnitor (tensorCoalgebraCarrier V)).inv =
          (HomologicalComplex.leftUnitor (tensorPowObj V m)).inv ≫
            HomologicalComplex.tensorHom
              (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)))
              (tensorCoalgebraIncl V m) :=
      MonoidalCategory.leftUnitor_inv_naturality (tensorCoalgebraIncl V m)
    rw [← Category.assoc, hnat, Category.assoc,
      HomologicalComplex.tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
  have hL1 : m = 0 + (m - 0) := by omega
  have hsplitL : splitMap V m ⟨0, Nat.zero_lt_succ m⟩ =
      eqToHom (congrArg (tensorPowObj V) hL1) ≫
        (tensorPowObj_add V 0 (m - 0)).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V 0)
          (tensorCoalgebraIncl V (m - 0)) := rfl
  have hnn0 : m - 0 = m := by omega
  have hL1' : m = 0 + m := by omega
  have hsplitL0 : splitMap V m ⟨0, Nat.zero_lt_succ m⟩ =
      eqToHom (congrArg (tensorPowObj V) hL1') ≫
        (tensorPowObj_add V 0 m).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V 0)
          (tensorCoalgebraIncl V m) :=
    Eq.rec (motive := fun x h => splitMap V m ⟨0, Nat.zero_lt_succ m⟩ =
        eqToHom (congrArg (tensorPowObj V)
          (hL1.trans (congrArg (fun y => 0 + y) h))) ≫
          (tensorPowObj_add V 0 x).hom ≫
          HomologicalComplex.tensorHom (tensorCoalgebraIncl V 0)
            (tensorCoalgebraIncl V x))
      hsplitL hnn0
  have hE_backL : eqToHom (congrArg (tensorPowObj V) hL1') ≫
          (tensorPowObj_add V 0 m).hom =
      (HomologicalComplex.leftUnitor (tensorPowObj V m)).inv := by
    have h1L : eqToHom (congrArg (tensorPowObj V) hL1') ≫
        (tensorPowObj_add V 0 m).hom ≫
        (HomologicalComplex.leftUnitor (tensorPowObj V m)).hom = 𝟙 _ := by
      rw [tensorPowObj_add_zero_left]
      have h2 : (eqToIso (congrArg (tensorPowObj V) (Nat.zero_add m))).hom =
          eqToHom (congrArg (tensorPowObj V) (Nat.zero_add m)) := rfl
      rw [h2, eqToHom_trans]
      rfl
    have hbackL : (HomologicalComplex.leftUnitor (tensorPowObj V m)).inv =
        eqToHom (congrArg (tensorPowObj V) hL1') ≫
          (tensorPowObj_add V 0 m).hom := by
      simpa using IsIso.inv_eq_of_inv_hom_id
        (f := (HomologicalComplex.leftUnitor (tensorPowObj V m)).hom)
        (g := eqToHom (congrArg (tensorPowObj V) hL1') ≫
          (tensorPowObj_add V 0 m).hom) h1L
    exact hbackL.symm
  have hU0 : (tensorCoalgebraUnitIso V).inv ≫ tensorCoalgebraIncl V 0 =
      tensorCoalgebraIncl V 0 := by
    have e1 : (tensorCoalgebraUnitIso V).inv =
        𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)) := rfl
    rw [e1]
    exact Category.id_comp _
  have hηι : HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
          (tensorCoalgebraIncl V m) =
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V 0)
          (tensorCoalgebraIncl V m) := by
    unfold tensorCoalgebraCoaug
    exact congrArg
      (fun x => HomologicalComplex.tensorHom x (tensorCoalgebraIncl V m)) hU0
  rw [step1, hsplitL0, ← Category.assoc, hE_backL]
  exact congrArg
    (fun x => (HomologicalComplex.leftUnitor (tensorPowObj V m)).inv ≫ x) hηι

omit [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)] in
/-- The counit kills positive-length inclusions. -/
theorem tensorCoalgebraIncl_counit_of_ne (V : CochainComplex (ModuleCat R) ℤ)
    {m : ℕ} (hm : m ≠ 0) :
    tensorCoalgebraIncl V m ≫ tensorCoalgebraCounit V = 0 := by
  rw [tensorCoalgebraIncl_counit]
  match m with
  | 0 => exact absurd rfl hm
  | _ + 1 => rfl

omit [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)] in
/-- The double-coaugmentation unit leg dies on positive lengths. -/
theorem tensorCoalgebraIncl_unitLeg_of_ne (V : CochainComplex (ModuleCat R) ℤ)
    {m : ℕ} (hm : m ≠ 0) :
    tensorCoalgebraIncl V m ≫
      (tensorCoalgebraCounit V ≫
        (HomologicalComplex.leftUnitor (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv ≫
        HomologicalComplex.tensorHom (tensorCoalgebraCoaug V)
          (tensorCoalgebraCoaug V)) = 0 := by
  rw [← Category.assoc, tensorCoalgebraIncl_counit_of_ne V hm,
    CategoryTheory.Limits.zero_comp]

/-- Reduced deconcatenation kills the length-zero inclusion: it factors
through `η ≫ Δbar = 0`. -/
theorem tensorCoalgebraIncl_zero_redComul (V : CochainComplex (ModuleCat R) ℤ) :
    tensorCoalgebraIncl V 0 ≫ tensorCoalgebraRedComul V = 0 := by
  have hηΔ := (tensorCoalgebra_isRedComul V).2.2.1
  have hι0 : tensorCoalgebraIncl V 0 =
      (tensorCoalgebraUnitIso V).hom ≫ tensorCoalgebraCoaug V := by
    unfold tensorCoalgebraCoaug
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [hι0, Category.assoc, hηΔ, CategoryTheory.Limits.comp_zero]

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- A split whose left leg is killed stays killed after tensoring with the
identity on the right. -/
theorem tensorCoalgebraSplit_kill (V : CochainComplex (ModuleCat R) ℤ)
    {m : ℕ} (j : Fin (m + 1)) {P : CochainComplex (ModuleCat R) ℤ}
    (F : tensorCoalgebraCarrier V ⟶ P)
    (h : tensorCoalgebraIncl V j.val ≫ F = 0) :
    splitMap V m j ≫
        HomologicalComplex.tensorHom F (𝟙 (tensorCoalgebraCarrier V)) = 0 := by
  unfold splitMap
  simp only [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom, h,
    CochainComplex.zero_tensorHom, CategoryTheory.Limits.comp_zero]

/-- Reduced deconcatenation followed by `F ⊗ 𝟙` dies on positive lengths
once every strictly-smaller inclusion is killed by `F`. The two unit-leg
survivors cancel against the endpoint splits of the deconcat sum. -/
theorem tensorCoalgebraIncl_redComul_kill
    (V : CochainComplex (ModuleCat R) ℤ) {m : ℕ} (hm : m ≠ 0)
    {P : CochainComplex (ModuleCat R) ℤ} (F : tensorCoalgebraCarrier V ⟶ P)
    (hvan : ∀ j : Fin (m + 1), j.val ≠ m →
      tensorCoalgebraIncl V j.val ≫ F = 0) :
    tensorCoalgebraIncl V m ≫ (tensorCoalgebraRedComul V ≫
        HomologicalComplex.tensorHom F (𝟙 (tensorCoalgebraCarrier V))) = 0 := by
  have hΔbar : tensorCoalgebraIncl V m ≫ tensorCoalgebraRedComul V =
      deconcatComponent V m -
        splitMap V m ⟨0, Nat.zero_lt_succ m⟩ -
        splitMap V m ⟨m, Nat.lt_succ_self m⟩ := by
    unfold tensorCoalgebraRedComul
    simp only [Preadditive.comp_add, Preadditive.comp_sub]
    rw [tensorCoalgebraIncl_deconcat, tensorCoalgebraIncl_redLegLeft,
      tensorCoalgebraIncl_redLegRight, tensorCoalgebraIncl_unitLeg_of_ne V hm]
    exact add_zero _
  have hdist : tensorCoalgebraIncl V m ≫ (tensorCoalgebraRedComul V ≫
          HomologicalComplex.tensorHom F (𝟙 (tensorCoalgebraCarrier V))) =
        (deconcatComponent V m ≫
          HomologicalComplex.tensorHom F (𝟙 (tensorCoalgebraCarrier V))) -
          (splitMap V m ⟨0, Nat.zero_lt_succ m⟩ ≫
            HomologicalComplex.tensorHom F (𝟙 (tensorCoalgebraCarrier V))) -
          (splitMap V m ⟨m, Nat.lt_succ_self m⟩ ≫
            HomologicalComplex.tensorHom F (𝟙 (tensorCoalgebraCarrier V))) := by
    rw [← Category.assoc, hΔbar, Preadditive.sub_comp, Preadditive.sub_comp]
  have huniv : deconcatComponent V m ≫
          HomologicalComplex.tensorHom F (𝟙 (tensorCoalgebraCarrier V)) =
      ∑ j : Fin (m + 1), (splitMap V m j ≫
        HomologicalComplex.tensorHom F (𝟙 (tensorCoalgebraCarrier V))) := by
    unfold deconcatComponent
    rw [Preadditive.sum_comp]
  have hvanish : ∀ j : Fin (m + 1), j ∈ Finset.univ →
      j ≠ ⟨m, Nat.lt_succ_self m⟩ →
      (splitMap V m j ≫
        HomologicalComplex.tensorHom F (𝟙 (tensorCoalgebraCarrier V))) = 0 := by
    intro j _ hj
    have hne : j.val ≠ m := fun heq => hj (Fin.ext heq)
    exact tensorCoalgebraSplit_kill V j F (hvan j hne)
  have hmem : ⟨m, Nat.lt_succ_self m⟩ ∉ (Finset.univ : Finset (Fin (m + 1))) →
      (splitMap V m ⟨m, Nat.lt_succ_self m⟩ ≫
        HomologicalComplex.tensorHom F (𝟙 (tensorCoalgebraCarrier V))) = 0 :=
    fun hcon => absurd (Finset.mem_univ _) hcon
  have hsingle : (∑ j : Fin (m + 1), (splitMap V m j ≫
          HomologicalComplex.tensorHom F (𝟙 (tensorCoalgebraCarrier V)))) =
      splitMap V m ⟨m, Nat.lt_succ_self m⟩ ≫
        HomologicalComplex.tensorHom F (𝟙 (tensorCoalgebraCarrier V)) :=
    Finset.sum_eq_single _ hvanish hmem
  have h0ne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).val ≠ m := by
    have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).val = 0 := rfl
    omega
  have hsplit0 : splitMap V m ⟨0, Nat.zero_lt_succ m⟩ ≫
        HomologicalComplex.tensorHom F (𝟙 (tensorCoalgebraCarrier V)) = 0 :=
    tensorCoalgebraSplit_kill V ⟨0, Nat.zero_lt_succ m⟩ F
      (hvan ⟨0, Nat.zero_lt_succ m⟩ h0ne)
  rw [hdist, huniv, hsingle, hsplit0, sub_zero, sub_self]

/-- Stage induction: every length-`m` inclusion with `m ≤ t` is killed by
the `(t+1)`-st reduced-power iterate. -/
theorem tensorCoalgebraIncl_redComulPowFrom
    (V : CochainComplex (ModuleCat R) ℤ) :
    ∀ (t m : ℕ), m ≤ t →
      tensorCoalgebraIncl V m ≫
        redComulPowFrom (tensorCoalgebraRedComul V) (t + 1) = 0 := by
  intro t
  induction t with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    rw [redComulPowFrom_succ]
    have h0 : tensorCoalgebraIncl V 0 ≫ (tensorCoalgebraRedComul V ≫
        HomologicalComplex.tensorHom
          (redComulPowFrom (tensorCoalgebraRedComul V) 0)
          (𝟙 (tensorCoalgebraCarrier V))) = 0 := by
      rw [← Category.assoc, tensorCoalgebraIncl_zero_redComul,
        CategoryTheory.Limits.zero_comp]
    exact h0
  | succ t ih =>
    intro m hm
    rw [redComulPowFrom_succ]
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : tensorCoalgebraIncl V 0 ≫ (tensorCoalgebraRedComul V ≫
          HomologicalComplex.tensorHom
            (redComulPowFrom (tensorCoalgebraRedComul V) (t + 1))
            (𝟙 (tensorCoalgebraCarrier V))) = 0 := by
        rw [← Category.assoc, tensorCoalgebraIncl_zero_redComul,
          CategoryTheory.Limits.zero_comp]
      exact h0
    · exact tensorCoalgebraIncl_redComul_kill V hm0 _
        (fun j hj => ih j.val (by have hjlt := j.is_lt; omega))

omit [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂] [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)] [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- Apply a ModuleCat morphism equation to an element. Private proof helper. -/
private theorem moduleCat_apply_congr {X Y : ModuleCat R} {f g : X ⟶ Y}
    (h : f = g) (y : X) : f y = g y :=
  congrArg (fun f : X ⟶ Y => f y) h

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- Every degree component of an element of the tensor coalgebra carrier is
a finite linear combination of summand inclusions. Transport along the
evaluation-at-`i` coproduct iso and the ModuleCat coproduct-DirectSum iso. -/
theorem tensorCoalgebraCarrier_X_eq_finset_sum
    (V : CochainComplex (ModuleCat R) ℤ) (i : ℤ)
    (x : (tensorCoalgebraCarrier V).X i) :
    ∃ (F : Finset ℕ) (y : ∀ m : ℕ, (tensorPowObj V m).X i),
      x = ∑ m ∈ F, (tensorCoalgebraIncl V m).f i (y m) := by
  classical
  let E := HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) i
  have hψ : ∀ (m : ℕ) (y : E.obj (tensorPowObj V m)),
      (ModuleCat.coprodIsoDirectSum
        (fun m : ℕ => E.obj (tensorPowObj V m))).inv
        (DirectSum.of (fun m : ℕ => E.obj (tensorPowObj V m)) m y) =
      Sigma.ι (fun m : ℕ => E.obj (tensorPowObj V m)) m y := by
    intro m y
    have h := ModuleCat.lof_coprodIsoDirectSum_inv
      (Z := fun m : ℕ => E.obj (tensorPowObj V m)) m
    have h2 := moduleCat_apply_congr h y
    simp only [CategoryTheory.comp_apply] at h2
    exact h2
  have hφ : ∀ (m : ℕ) (y : E.obj (tensorPowObj V m)),
      (PreservesCoproduct.iso E (fun m : ℕ => tensorPowObj V m)).inv
        (Sigma.ι (fun m : ℕ => E.obj (tensorPowObj V m)) m y) =
      E.map (Sigma.ι (fun m : ℕ => tensorPowObj V m) m) y := by
    intro m y
    have h := ι_comp_sigmaComparison E (fun m : ℕ => tensorPowObj V m) m
    rw [← PreservesCoproduct.inv_hom] at h
    have h2 := moduleCat_apply_congr h y
    simp only [CategoryTheory.comp_apply] at h2
    exact h2
  have hterm : ∀ (m : ℕ) (y : E.obj (tensorPowObj V m)),
      (PreservesCoproduct.iso E (fun m : ℕ => tensorPowObj V m)).inv
        ((ModuleCat.coprodIsoDirectSum
          (fun m : ℕ => E.obj (tensorPowObj V m))).inv
          (DirectSum.of (fun m : ℕ => E.obj (tensorPowObj V m)) m y)) =
      (tensorCoalgebraIncl V m).f i y := by
    intro m y
    rw [hψ m y]
    exact hφ m y
  set D : DirectSum ℕ (fun m : ℕ => E.obj (tensorPowObj V m)) :=
    (ModuleCat.coprodIsoDirectSum
      (fun m : ℕ => E.obj (tensorPowObj V m))).hom
      ((PreservesCoproduct.iso E
        (fun m : ℕ => tensorPowObj V m)).hom x) with hD
  have hxy : D = ∑ m ∈ D.support,
      DirectSum.of (fun m : ℕ => E.obj (tensorPowObj V m)) m (D m) :=
    (DirectSum.sum_support_of D).symm
  have h1 := ModuleCat.inv_hom_apply
    (PreservesCoproduct.iso E (fun m : ℕ => tensorPowObj V m)) x
  have h2 := ModuleCat.inv_hom_apply
    (ModuleCat.coprodIsoDirectSum (fun m : ℕ => E.obj (tensorPowObj V m)))
  have e1 : x = (PreservesCoproduct.iso E (fun m : ℕ => tensorPowObj V m)).inv
      ((ModuleCat.coprodIsoDirectSum
        (fun m : ℕ => E.obj (tensorPowObj V m))).inv D) := by
    rw [hD, h2, h1]
  have e2 : (PreservesCoproduct.iso E (fun m : ℕ => tensorPowObj V m)).inv
      ((ModuleCat.coprodIsoDirectSum
        (fun m : ℕ => E.obj (tensorPowObj V m))).inv D) =
      ∑ m ∈ D.support, (tensorCoalgebraIncl V m).f i (D m) := by
    conv_lhs => rw [hxy]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    exact hterm m (D m)
  refine ⟨D.support, fun m => D m, ?_⟩
  change x = ∑ m ∈ D.support, (tensorCoalgebraIncl V m).f i (D m)
  exact e1.trans e2

/-- The tensor coalgebra is elementwise conilpotent: every homogeneous
element dies at the stage given by its finite length support. -/
theorem tensorCoalgebra_isConilpotent (V : CochainComplex (ModuleCat R) ℤ) :
    IsConilpotent (tensorCoalgebraCoaug V) (tensorCoalgebraRedComul V) := by
  refine ⟨tensorCoalgebra_isRedComul V, ?_⟩
  intro i x
  obtain ⟨F, y, hxy⟩ := tensorCoalgebraCarrier_X_eq_finset_sum V i x
  refine ⟨F.sup id, ?_⟩
  change ((redComulPowFrom (tensorCoalgebraRedComul V) (F.sup id + 1)).f i) x = 0
  rw [hxy]
  simp only [map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hkill := tensorCoalgebraIncl_redComulPowFrom V (F.sup id) m
    (Finset.le_sup (f := id) hm)
  have h2 := congrArg (fun g => g.f i) hkill
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at h2
  have h3 := moduleCat_apply_congr h2 (y m)
  simp only [CategoryTheory.comp_apply] at h3
  exact h3

end CochainComplex
