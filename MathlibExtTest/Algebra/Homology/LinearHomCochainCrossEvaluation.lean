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

public import MathlibExt.Algebra.Homology.LinearHomCochainCrossEvaluation
public import MathlibExt.Algebra.Homology.LinearHomCochainHomologyComparisonModuleCat
public import MathlibExt.Algebra.Homology.CochainGradedPairingHomologyLaws
public import MathlibExt.Algebra.Homology.ChainGradedPairingHomology
public import MathlibExt.Algebra.Homology.LinearYonedaCochainPairingNaturality
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Concrete values of external Hom cross-evaluation

Single complexes over the integers in odd degrees one and three give an independent
representative calculation of the external evaluation value nine. Exchanging factors gives
four, and inserting an extra Koszul sign gives negative nine. Generic comparison and
homotopy formulas retain the actual chain, coefficient, cycle and cohomology maps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

universe u

namespace HomologicalComplex

variable (R : Type u) [CommRing R]

/-- The monoidal structure on chain complexes of `R`-modules. -/
noncomputable local instance crossEvaluationTestMonoidalCategory :
    MonoidalCategory (ChainComplex (ModuleCat.{u} R) ℕ) :=
  HomologicalComplex.monoidalCategory
    (ModuleCat.{u} R) (ComplexShape.down ℕ)

/-- Endpoint consistency: specialising the homotopy cross-evaluation theorem
to identity cross and coproduct maps recovers the tensor evaluation theorem.
This pins the relative orientation of the two endpoints — the external
cohomology product sits in the left tensor factor and the homology cross
product in the right factor, both before the factor evaluations — since the
derivation only typechecks with that placement. -/
example {K₁ K₂ : ChainComplex (ModuleCat.{u} R) ℕ} [K₁.HasTensor K₂]
    (M N L : ModuleCat.{u} R) (mu : M ⊗ N ⟶ L) (p q : ℕ) :
    (((linearYonedaCochainGradedPairing R (ModuleCat.{u} R)
        (𝟙 (tensorObj K₁ K₂)) mu).pairHomology p q) ⊗ₘ
      (ChainGradedPairing.pairHomology
        (𝟙 (tensorObj K₁ K₂))
        (ChainGradedPairing.homologyDescentData
          (𝟙 (tensorObj K₁ K₂))) p q)) ≫
      linearHomCochainEvaluationHomology R (tensorObj K₁ K₂) L (p + q) =
    tensorμ
        (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) M).obj
          (op K₁)).homology p)
        (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) N).obj
          (op K₂)).homology q)
        (K₁.homology p) (K₂.homology q) ≫
      (linearHomCochainEvaluationHomology R K₁ M p ⊗ₘ
        linearHomCochainEvaluationHomology R K₂ N q) ≫ mu := by
  have h := linearHomCochainCrossEvaluation_of_homotopy R
    (𝟙 (tensorObj K₁ K₂)) (𝟙 (tensorObj K₁ K₂)) (𝟙 (tensorObj K₁ K₂))
    (_root_.Homotopy.ofEq (by simp)) M N L mu p q
  simpa using h

/-- Degree-zero boundary of the tensor evaluation: at `p = q = 0` the
total degree is `0`, with no hidden successor shift. -/
example {K₁ K₂ : ChainComplex (ModuleCat.{u} R) ℕ} [K₁.HasTensor K₂]
    (M N L : ModuleCat.{u} R) (mu : M ⊗ N ⟶ L) :
    (((linearYonedaCochainGradedPairing R (ModuleCat.{u} R)
        (𝟙 (tensorObj K₁ K₂)) mu).pairHomology 0 0) ⊗ₘ
      (ChainGradedPairing.pairHomology
        (𝟙 (tensorObj K₁ K₂))
        (ChainGradedPairing.homologyDescentData
          (𝟙 (tensorObj K₁ K₂))) 0 0)) ≫
      linearHomCochainEvaluationHomology R (tensorObj K₁ K₂) L 0 =
    tensorμ
        (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) M).obj
          (op K₁)).homology 0)
        (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) N).obj
          (op K₂)).homology 0)
        (K₁.homology 0) (K₂.homology 0) ≫
      (linearHomCochainEvaluationHomology R K₁ M 0 ⊗ₘ
        linearHomCochainEvaluationHomology R K₂ N 0) ≫ mu := by
  simpa using linearHomCochainTensorEvaluation R M N L mu 0 0

/-! ## Concrete single-complex numerics over `ℤ`

The two chain complexes are singles with value `ℤ × ℤ` in the unequal odd
degrees `1` and `3` (total degree `4`).  The cocycles are
`(a, b) ↦ a + 2b` and `(a, b) ↦ 3a + b`, the cycles are `(1, 1)` and
`(1, 0)`, and the coefficient pairing is multiplication, so the tensor
evaluation on the pure tensor of the four classes is `3 * 3 = 9`.
Exchanging the factors would give `(1 + 2 * 0) * (3 * 1 + 1) = 4`, and a
spurious Koszul sign `(-1) ^ (1 * 3)` would give `-9`, so the value pins
factor order, total degree, and sign conventions.  The computation goes
through representatives, the comparison's factorisation on cycles, and
the `ModuleCat` uncurry identification, without invoking the tensor
evaluation or cross-evaluation theorems under test. -/

/-- The linear Hom-cochain functor over `ℤ` uses `ModuleCat.instLinear`.
Its comparison and cycle descent use the same linear structure, which may
differ from the `Linear.preadditiveIntLinear` instance selected by synthesis. -/
private abbrev LHFℤ (M : ModuleCat ℤ) :=
  @linearHomCochainComplexFunctor ℤ _ (ModuleCat ℤ) _ _
    ModuleCat.instLinear M

/-- Cycle descent over `ℤ` at the fixed `ModuleCat` linear structure. -/
private abbrev cycleDescℤ :=
  @linearHomCochainCycleDesc ℤ _ (ModuleCat ℤ) _ _
    ModuleCat.instLinear

/-- The cycles comparison over `ℤ` at the fixed `ModuleCat` linear
structure. -/
private abbrev cyclesComparisonℤ :=
  @linearHomCochainCyclesComparison ℤ _ (ModuleCat ℤ) _ _
    ModuleCat.instLinear

private abbrev A2 : ModuleCat ℤ := ModuleCat.of ℤ (ℤ × ℤ)

private abbrev Z1 : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- `(a, b) ↦ a + 2b`. -/
private noncomputable def phiLin1 : (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.fst ℤ ℤ ℤ + 2 • LinearMap.snd ℤ ℤ ℤ

/-- `(a, b) ↦ 3a + b`. -/
private noncomputable def phiLin2 : (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  3 • LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ

/-- The single chain complex with `ℤ × ℤ` in degree `1`. -/
private abbrev K1 : ChainComplex (ModuleCat ℤ) ℕ :=
  (HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.down ℕ) 1).obj A2

/-- The single chain complex with `ℤ × ℤ` in degree `3`. -/
private abbrev K2 : ChainComplex (ModuleCat ℤ) ℕ :=
  (HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.down ℕ) 3).obj A2

/-- The degree-`1` cochain given by `phiLin1`. -/
private abbrev phi1 : K1.X 1 ⟶ Z1 :=
  (singleObjXSelf (ComplexShape.down ℕ) 1 A2).hom ≫ ModuleCat.ofHom phiLin1

/-- The degree-`3` cochain given by `phiLin2`. -/
private abbrev psi2 : K2.X 3 ⟶ Z1 :=
  (singleObjXSelf (ComplexShape.down ℕ) 3 A2).hom ≫ ModuleCat.ofHom phiLin2

/-- The degree-`1` chain cycle given by `(1, 1)`. -/
private abbrev x1 : K1.cycles 1 :=
  (singleObjCyclesSelfIso (ComplexShape.down ℕ) 1 A2).inv.hom (1, 1)

/-- The degree-`3` chain cycle given by `(1, 0)`. -/
private abbrev y2 : K2.cycles 3 :=
  (singleObjCyclesSelfIso (ComplexShape.down ℕ) 3 A2).inv.hom (1, 0)

/-- The Hom-cochain complex of `K1` with coefficients `ℤ`. -/
private abbrev D1 : CochainComplex (ModuleCat ℤ) ℕ :=
  (LHFℤ Z1).obj (op K1)

/-- The Hom-cochain complex of `K2` with coefficients `ℤ`. -/
private abbrev D2 : CochainComplex (ModuleCat ℤ) ℕ :=
  (LHFℤ Z1).obj (op K2)

private lemma D1_sc_g : (D1.sc 1).g = 0 := by
  simp only [shortComplexFunctor_obj_g]
  change ((@linearYoneda ℤ _ (ModuleCat ℤ) _ _
    ModuleCat.instLinear).obj Z1).map (K1.d _ _).op = 0
  rw [single_obj_d]
  simp only [op_zero, Functor.map_zero]

private lemma D2_sc_g : (D2.sc 3).g = 0 := by
  simp only [shortComplexFunctor_obj_g]
  change ((@linearYoneda ℤ _ (ModuleCat ℤ) _ _
    ModuleCat.instLinear).obj Z1).map (K2.d _ _).op = 0
  rw [single_obj_d]
  simp only [op_zero, Functor.map_zero]

/-- The cochain cycle corresponding to `phi1`. -/
private noncomputable def z1 : D1.cycles 1 :=
  (@asIso _ _ _ _ (D1.iCycles 1)
    (ShortComplex.isIso_iCycles (D1.sc 1) D1_sc_g)).inv.hom phi1

/-- The cochain cycle corresponding to `psi2`. -/
private noncomputable def z2 : D2.cycles 3 :=
  (@asIso _ _ _ _ (D2.iCycles 3)
    (ShortComplex.isIso_iCycles (D2.sc 3) D2_sc_g)).inv.hom psi2

private lemma iC_z1 : (D1.iCycles 1).hom z1 = phi1 := by
  change (D1.iCycles 1).hom ((@asIso _ _ _ _ (D1.iCycles 1)
    (ShortComplex.isIso_iCycles (D1.sc 1) D1_sc_g)).inv.hom phi1) = phi1
  exact ConcreteCategory.congr_hom
    (@asIso _ _ _ _ (D1.iCycles 1)
      (ShortComplex.isIso_iCycles (D1.sc 1) D1_sc_g)).inv_hom_id phi1

private lemma iC_z2 : (D2.iCycles 3).hom z2 = psi2 := by
  change (D2.iCycles 3).hom ((@asIso _ _ _ _ (D2.iCycles 3)
    (ShortComplex.isIso_iCycles (D2.sc 3) D2_sc_g)).inv.hom psi2) = psi2
  exact ConcreteCategory.congr_hom
    (@asIso _ _ _ _ (D2.iCycles 3)
      (ShortComplex.isIso_iCycles (D2.sc 3) D2_sc_g)).inv_hom_id psi2

private lemma phi1_x1 : phi1.hom ((K1.iCycles 1).hom x1) = 3 := by
  rw [show (K1.iCycles 1).hom x1 =
    (singleObjXSelf (ComplexShape.down ℕ) 1 A2).inv.hom (1, 1) from
    ConcreteCategory.congr_hom
      (singleObjCyclesSelfIso_inv_iCycles (ComplexShape.down ℕ) 1 A2) (1, 1)]
  show ((singleObjXSelf (ComplexShape.down ℕ) 1 A2).hom ≫
      ModuleCat.ofHom phiLin1).hom
    ((singleObjXSelf (ComplexShape.down ℕ) 1 A2).inv.hom (1, 1)) = 3
  rw [ModuleCat.comp_apply]
  rw [show (singleObjXSelf (ComplexShape.down ℕ) 1 A2).hom.hom
      ((singleObjXSelf (ComplexShape.down ℕ) 1 A2).inv.hom (1, 1)) = (1, 1) from
    ConcreteCategory.congr_hom
      (singleObjXSelf (ComplexShape.down ℕ) 1 A2).inv_hom_id (1, 1)]
  rfl

private lemma psi2_y2 : psi2.hom ((K2.iCycles 3).hom y2) = 3 := by
  rw [show (K2.iCycles 3).hom y2 =
    (singleObjXSelf (ComplexShape.down ℕ) 3 A2).inv.hom (1, 0) from
    ConcreteCategory.congr_hom
      (singleObjCyclesSelfIso_inv_iCycles (ComplexShape.down ℕ) 3 A2) (1, 0)]
  show ((singleObjXSelf (ComplexShape.down ℕ) 3 A2).hom ≫
      ModuleCat.ofHom phiLin2).hom
    ((singleObjXSelf (ComplexShape.down ℕ) 3 A2).inv.hom (1, 0)) = 3
  rw [ModuleCat.comp_apply]
  rw [show (singleObjXSelf (ComplexShape.down ℕ) 3 A2).hom.hom
      ((singleObjXSelf (ComplexShape.down ℕ) 3 A2).inv.hom (1, 0)) = (1, 0) from
    ConcreteCategory.congr_hom
      (singleObjXSelf (ComplexShape.down ℕ) 3 A2).inv_hom_id (1, 0)]
  rfl

/-- Multiplication `ℤ ⊗ ℤ ⟶ ℤ`. -/
private abbrev muZ : Z1 ⊗ Z1 ⟶ Z1 := ModuleCat.ofHom (TensorProduct.lid ℤ ℤ)

/-- On pure tensors of representative classes, the tensor evaluation
composite is evaluation on the paired cycle classes. -/
private theorem tensorEvaluation_single_factor :
    ((((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ)
        (𝟙 (tensorObj K1 K2)) muZ).pairHomology 1 3) ⊗ₘ
      (ChainGradedPairing.pairHomology
        (𝟙 (tensorObj K1 K2))
        (ChainGradedPairing.homologyDescentData
          (𝟙 (tensorObj K1 K2))) 1 3)) ≫
      linearHomCochainEvaluationHomology ℤ (tensorObj K1 K2) Z1 (1 + 3)).hom
    ((((D1.homologyπ 1).hom z1) ⊗ₜ[ℤ] ((D2.homologyπ 3).hom z2)) ⊗ₜ[ℤ]
      (((K1.homologyπ 1).hom x1) ⊗ₜ[ℤ] ((K2.homologyπ 3).hom y2))) =
  (linearHomCochainEvaluationHomology ℤ (tensorObj K1 K2) Z1 (1 + 3)).hom
    ((((LHFℤ Z1).obj
        (op (tensorObj K1 K2))).homologyπ (1 + 3)).hom
        (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
          muZ).pairCycles
          1 3).hom (z1 ⊗ₜ[ℤ] z2)) ⊗ₜ[ℤ]
      ((tensorObj K1 K2).homologyπ (1 + 3)).hom
        ((ChainGradedPairing.pairCycles (𝟙 (tensorObj K1 K2))
          (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2)))
          1 3).hom (x1 ⊗ₜ[ℤ] y2))) := by
  have hcup := HomologicalComplex.CochainGradedPairing.pairHomology_π_apply ℤ
    (linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2)) muZ) 1 3 z1 z2
  have hcross := ConcreteCategory.congr_hom
    (ChainGradedPairing.tensor_homologyπ_comp_pairHomology (𝟙 (tensorObj K1 K2))
      (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2))) 1 3)
    (x1 ⊗ₜ[ℤ] y2)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at hcross
  exact congrArg
    (linearHomCochainEvaluationHomology ℤ (tensorObj K1 K2) Z1 (1 + 3)).hom
    (congrArg₂ (TensorProduct.tmul ℤ) hcup hcross)

/-- The comparison on the tensor complex, with internal-hom codomain. -/
private noncomputable abbrev cT :
    (((LHFℤ Z1).obj
        (op (tensorObj K1 K2))).homology (1 + 3)) ⟶
      (ihom ((tensorObj K1 K2).homology (1 + 3))).obj Z1 :=
  linearHomCochainHomologyComparisonModuleCat ℤ (tensorObj K1 K2) Z1 (1 + 3)

/-- Evaluation on the paired cycle classes is `3 * 3 = 9`: the external
cohomology product pairs `phi1` with `x1` and `psi2` with `y2` (not the
other way around), in total degree `1 + 3`, with no extra sign. -/
private theorem tensorEvaluation_single_eval :
    (linearHomCochainEvaluationHomology ℤ (tensorObj K1 K2) Z1 (1 + 3)).hom
    ((((LHFℤ Z1).obj
        (op (tensorObj K1 K2))).homologyπ (1 + 3)).hom
        (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
          muZ).pairCycles
          1 3).hom (z1 ⊗ₜ[ℤ] z2)) ⊗ₜ[ℤ]
      ((tensorObj K1 K2).homologyπ (1 + 3)).hom
        ((ChainGradedPairing.pairCycles (𝟙 (tensorObj K1 K2))
          (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2)))
          1 3).hom (x1 ⊗ₜ[ℤ] y2))) = 9 := by
  have hswap : (linearHomCochainEvaluationHomology ℤ (tensorObj K1 K2) Z1 (1 + 3)).hom
        ((((LHFℤ Z1).obj
            (op (tensorObj K1 K2))).homologyπ (1 + 3)).hom
            (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
              muZ).pairCycles
              1 3).hom (z1 ⊗ₜ[ℤ] z2)) ⊗ₜ[ℤ]
          ((tensorObj K1 K2).homologyπ (1 + 3)).hom
            ((ChainGradedPairing.pairCycles (𝟙 (tensorObj K1 K2))
              (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2)))
              1 3).hom (x1 ⊗ₜ[ℤ] y2))) =
      ((β_ ((tensorObj K1 K2).homology (1 + 3))
          (((LHFℤ Z1).obj
            (op (tensorObj K1 K2))).homology (1 + 3))).hom ≫
        linearHomCochainEvaluationHomology ℤ (tensorObj K1 K2) Z1 (1 + 3)).hom
        (((tensorObj K1 K2).homologyπ (1 + 3)).hom
            ((ChainGradedPairing.pairCycles (𝟙 (tensorObj K1 K2))
              (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2)))
              1 3).hom (x1 ⊗ₜ[ℤ] y2)) ⊗ₜ[ℤ]
          (((LHFℤ Z1).obj
            (op (tensorObj K1 K2))).homologyπ (1 + 3)).hom
            (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
              muZ).pairCycles
              1 3).hom (z1 ⊗ₜ[ℤ] z2))) :=
    congrArg (linearHomCochainEvaluationHomology ℤ (tensorObj K1 K2) Z1 (1 + 3)).hom
      (ModuleCat.MonoidalCategory.braiding_hom_apply
        (((tensorObj K1 K2).homologyπ (1 + 3)).hom
          ((ChainGradedPairing.pairCycles (𝟙 (tensorObj K1 K2))
            (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2)))
            1 3).hom (x1 ⊗ₜ[ℤ] y2)))
        ((((LHFℤ Z1).obj
            (op (tensorObj K1 K2))).homologyπ (1 + 3)).hom
          (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
            muZ).pairCycles
            1 3).hom (z1 ⊗ₜ[ℤ] z2)))).symm
  have hU := ConcreteCategory.congr_hom
    (linearHomCochainHomologyComparisonModuleCat_uncurry ℤ (tensorObj K1 K2) Z1 (1 + 3))
    (((tensorObj K1 K2).homologyπ (1 + 3)).hom
        ((ChainGradedPairing.pairCycles (𝟙 (tensorObj K1 K2))
          (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2)))
          1 3).hom (x1 ⊗ₜ[ℤ] y2)) ⊗ₜ[ℤ]
      (((LHFℤ Z1).obj
        (op (tensorObj K1 K2))).homologyπ (1 + 3)).hom
        (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
          muZ).pairCycles
          1 3).hom (z1 ⊗ₜ[ℤ] z2)))
  have hunc : (MonoidalClosed.uncurry cT).hom
        (((tensorObj K1 K2).homologyπ (1 + 3)).hom
            ((ChainGradedPairing.pairCycles (𝟙 (tensorObj K1 K2))
              (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2)))
              1 3).hom (x1 ⊗ₜ[ℤ] y2)) ⊗ₜ[ℤ]
          (((LHFℤ Z1).obj
            (op (tensorObj K1 K2))).homologyπ (1 + 3)).hom
            (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
              muZ).pairCycles
              1 3).hom (z1 ⊗ₜ[ℤ] z2))) =
      ((linearHomCochainHomologyComparisonModuleCat ℤ (tensorObj K1 K2) Z1 (1 + 3)).hom
          ((((LHFℤ Z1).obj
            (op (tensorObj K1 K2))).homologyπ (1 + 3)).hom
            (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
              muZ).pairCycles
              1 3).hom (z1 ⊗ₜ[ℤ] z2)))).hom
        (((tensorObj K1 K2).homologyπ (1 + 3)).hom
          ((ChainGradedPairing.pairCycles (𝟙 (tensorObj K1 K2))
            (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2)))
            1 3).hom (x1 ⊗ₜ[ℤ] y2))) :=
    ModuleCat.monoidalClosed_uncurry cT _ _
  have hπT : (((LHFℤ Z1).obj
          (op (tensorObj K1 K2))).homologyπ (1 + 3)) ≫
        linearHomCochainHomologyComparisonModuleCat ℤ (tensorObj K1 K2) Z1 (1 + 3) =
      cyclesComparisonℤ (tensorObj K1 K2) Z1 (1 + 3) := by
    apply ShortComplex.π_descHomology
  have hcompcup :
      (linearHomCochainHomologyComparisonModuleCat ℤ (tensorObj K1 K2) Z1 (1 + 3)).hom
          ((((LHFℤ Z1).obj
            (op (tensorObj K1 K2))).homologyπ (1 + 3)).hom
            (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
              muZ).pairCycles
              1 3).hom (z1 ⊗ₜ[ℤ] z2))) =
        cycleDescℤ (tensorObj K1 K2) Z1 (1 + 3)
          (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
            muZ).pairCycles
            1 3).hom (z1 ⊗ₜ[ℤ] z2)) := by
    have h := ConcreteCategory.congr_hom hπT
      (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2)) muZ).pairCycles
        1 3).hom (z1 ⊗ₜ[ℤ] z2))
    rw [ModuleCat.comp_apply] at h
    refine h.trans ?_
    exact (@linearHomCochainCyclesComparison_hom_apply ℤ _ (ModuleCat ℤ) _ _
      ModuleCat.instLinear (tensorObj K1 K2)
      Z1 (1 + 3) _).symm
  have hfac : (cycleDescℤ (tensorObj K1 K2) Z1 (1 + 3)
          (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
            muZ).pairCycles
            1 3).hom (z1 ⊗ₜ[ℤ] z2))).hom
        (((tensorObj K1 K2).homologyπ (1 + 3)).hom
          ((ChainGradedPairing.pairCycles (𝟙 (tensorObj K1 K2))
            (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2)))
            1 3).hom (x1 ⊗ₜ[ℤ] y2))) =
      ((((LHFℤ Z1).obj
          (op (tensorObj K1 K2))).iCycles (1 + 3)).hom
          (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
            muZ).pairCycles
            1 3).hom (z1 ⊗ₜ[ℤ] z2))).hom
        (((tensorObj K1 K2).iCycles (1 + 3)).hom
          ((ChainGradedPairing.pairCycles (𝟙 (tensorObj K1 K2))
            (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2)))
            1 3).hom (x1 ⊗ₜ[ℤ] y2))) := by
    have h := ConcreteCategory.congr_hom
      (@linearHomCochainCycleDesc_fac ℤ _ (ModuleCat ℤ) _ _
        ModuleCat.instLinear (tensorObj K1 K2) Z1 (1 + 3)
        (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
          muZ).pairCycles
          1 3).hom (z1 ⊗ₜ[ℤ] z2)))
      ((ChainGradedPairing.pairCycles (𝟙 (tensorObj K1 K2))
          (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2)))
          1 3).hom (x1 ⊗ₜ[ℤ] y2))
    rw [ModuleCat.comp_apply] at h
    exact h.trans (ModuleCat.comp_apply _ _ _)
  have hcupi : (((LHFℤ Z1).obj
          (op (tensorObj K1 K2))).iCycles (1 + 3)).hom
        (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
          muZ).pairCycles
          1 3).hom (z1 ⊗ₜ[ℤ] z2)) =
      linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi1 psi2 := by
    have h := ConcreteCategory.congr_hom
      ((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
        muZ).pairCycles_i 1 3)
      (z1 ⊗ₜ[ℤ] z2)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, iC_z1, iC_z2] at h
    have hpair : ((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
      muZ).pair
          1 3).hom (phi1 ⊗ₜ[ℤ] psi2) =
        linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi1 psi2 := by
      have ht := linearYonedaCochainPair_tmul ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2)) muZ 1 3
        phi1 psi2
      rw [HomologicalComplex.id_f, Category.id_comp] at ht
      rwa [linearYonedaCochainGradedPairing_pair]
    exact h.trans hpair
  have hinclcup :
      (((LHFℤ Z1).obj
          (op (tensorObj K1 K2))).iCycles (1 + 3)).hom
          (((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2))
            muZ).pairCycles
            1 3).hom (z1 ⊗ₜ[ℤ] z2)) =
        linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi1 psi2 :=
    hcupi
  have hcrossi : ((tensorObj K1 K2).iCycles (1 + 3)).hom
        ((ChainGradedPairing.pairCycles (𝟙 (tensorObj K1 K2))
          (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2)))
          1 3).hom (x1 ⊗ₜ[ℤ] y2)) =
      (ιTensorObj K1 K2 1 3 (1 + 3) rfl).hom
        (((K1.iCycles 1).hom x1) ⊗ₜ[ℤ] ((K2.iCycles 3).hom y2)) := by
    have h := ConcreteCategory.congr_hom
      (ChainGradedPairing.pairCycles_i (𝟙 (tensorObj K1 K2))
        (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2))) 1 3)
      (x1 ⊗ₜ[ℤ] y2)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul] at h
    have hpairι : ChainGradedPairing.pair (𝟙 (tensorObj K1 K2)) 1 3 =
        ιTensorObj K1 K2 1 3 (1 + 3) rfl := by
      unfold ChainGradedPairing.pair
      rw [HomologicalComplex.id_f, Category.comp_id]
    rwa [hpairι] at h
  have hdesc : (linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi1 psi2).hom
        ((ιTensorObj K1 K2 1 3 (1 + 3) rfl).hom
          (((K1.iCycles 1).hom x1) ⊗ₜ[ℤ] ((K2.iCycles 3).hom y2))) =
      muZ.hom (phi1.hom ((K1.iCycles 1).hom x1) ⊗ₜ[ℤ]
        psi2.hom ((K2.iCycles 3).hom y2)) := by
    have h := ConcreteCategory.congr_hom
      (ιTensorObj_comp_linearYonedaPairingDescOfEq (ModuleCat.{0} ℤ) muZ 1 3 (1 + 3) 1 3 rfl rfl
        phi1 psi2)
      (((K1.iCycles 1).hom x1) ⊗ₜ[ℤ] ((K2.iCycles 3).hom y2))
    rw [dite_eq_left rfl, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul] at h
    exact h
  have hmu : muZ.hom ((3 : Z1) ⊗ₜ[ℤ] (3 : Z1)) = 9 := by
    show TensorProduct.lid ℤ ℤ ((3 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) = 9
    rw [TensorProduct.lid_tmul]
    rfl
  exact hswap.trans (hU.symm.trans (hunc.trans
    ((congrArg (fun f : (tensorObj K1 K2).homology (1 + 3) ⟶ Z1 =>
        f.hom (((tensorObj K1 K2).homologyπ (1 + 3)).hom
          ((ChainGradedPairing.pairCycles (𝟙 (tensorObj K1 K2))
            (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2)))
            1 3).hom (x1 ⊗ₜ[ℤ] y2)))) hcompcup).trans
      (hfac.trans
        ((congrArg (fun f : (tensorObj K1 K2).X (1 + 3) ⟶ Z1 =>
            f.hom (((tensorObj K1 K2).iCycles (1 + 3)).hom
              ((ChainGradedPairing.pairCycles (𝟙 (tensorObj K1 K2))
                (ChainGradedPairing.homologyDescentData (𝟙 (tensorObj K1 K2)))
                1 3).hom (x1 ⊗ₜ[ℤ] y2)))) hinclcup).trans
          ((congrArg (linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi1 psi2).hom
            hcrossi).trans
            (hdesc.trans
              ((congrArg muZ.hom
                  (congrArg₂ (TensorProduct.tmul ℤ) phi1_x1 psi2_y2)).trans
                hmu))))))))

/-- The tensor evaluation composite evaluates the pure tensor of the four
representative classes to `9`, in degrees `1` and `3`. -/
example : ((((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ)
        (𝟙 (tensorObj K1 K2)) muZ).pairHomology 1 3) ⊗ₘ
      (ChainGradedPairing.pairHomology
        (𝟙 (tensorObj K1 K2))
        (ChainGradedPairing.homologyDescentData
          (𝟙 (tensorObj K1 K2))) 1 3)) ≫
      linearHomCochainEvaluationHomology ℤ (tensorObj K1 K2) Z1 (1 + 3)).hom
    ((((D1.homologyπ 1).hom z1) ⊗ₜ[ℤ] ((D2.homologyπ 3).hom z2)) ⊗ₜ[ℤ]
      (((K1.homologyπ 1).hom x1) ⊗ₜ[ℤ] ((K2.homologyπ 3).hom y2))) = 9 :=
  tensorEvaluation_single_factor.trans tensorEvaluation_single_eval

/-- The same numeric for the cross evaluation with identity cross product,
coproduct, and diagonal: the composite is the tensor evaluation above. -/
example : ((((linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ)
        (𝟙 (tensorObj K1 K2)) muZ).pairHomology 1 3) ⊗ₘ
      (ChainGradedPairing.pairHomology
        (𝟙 (tensorObj K1 K2))
        (ChainGradedPairing.homologyDescentData
          (𝟙 (tensorObj K1 K2))) 1 3 ≫
        (tensorObj K1 K2).homologyMap (𝟙 (tensorObj K1 K2)) (1 + 3))) ≫
      linearHomCochainEvaluationHomology ℤ (tensorObj K1 K2) Z1 (1 + 3)).hom
    ((((D1.homologyπ 1).hom z1) ⊗ₜ[ℤ] ((D2.homologyπ 3).hom z2)) ⊗ₜ[ℤ]
      (((K1.homologyπ 1).hom x1) ⊗ₜ[ℤ] ((K2.homologyπ 3).hom y2))) = 9 := by
  simpa only [HomologicalComplex.homologyMap_id, Category.comp_id] using
    tensorEvaluation_single_factor.trans tensorEvaluation_single_eval

/-!
## Two nonidentity input maps in the Yoneda square

The same degree-(1,3) representatives are transported by twice the identity
and three times the identity. Both routes evaluate to54 on the original pure
tensor. Omitting the first transport gives27; omitting the second gives18.
These computations use the actual diagonal and cochain maps, independently
of the naturality equality. The preceding odd-sign and order controls and
the following one-sided rational homotopy retain their original values.
-/

/- Author of the two-input importing client: @toskua and Codex. -/

private abbrev twoInputMap₁ (a : ℤ) : K1 ⟶ K1 := a • 𝟙 K1
private abbrev twoInputMap₂ (b : ℤ) : K2 ⟶ K2 := b • 𝟙 K2
private abbrev twoInputMap₃ (a b : ℤ) : tensorObj K1 K2 ⟶ tensorObj K1 K2 :=
  tensorHom (twoInputMap₁ a) (twoInputMap₂ b)

private abbrev twoInputPair :=
  (linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ)
    (𝟙 (tensorObj K1 K2)) muZ).pair 1 3

private abbrev twoInputLeft (a b : ℤ) :=
  twoInputPair ≫ ((LHFℤ Z1).map (twoInputMap₃ a b).op).f (1 + 3)

private abbrev twoInputRight (a b : ℤ) :=
  (((LHFℤ Z1).map (twoInputMap₁ a).op).f 1 ⊗ₘ
    ((LHFℤ Z1).map (twoInputMap₂ b).op).f 3) ≫ twoInputPair

private abbrev twoInputCochainPoint : D1.X 1 ⊗ D2.X 3 := phi1 ⊗ₜ[ℤ] psi2
private abbrev twoInputChainTensor : K1.X 1 ⊗ K2.X 3 :=
  (K1.iCycles 1).hom x1 ⊗ₜ[ℤ] (K2.iCycles 3).hom y2
private abbrev twoInputChainPoint : (tensorObj K1 K2).X (1 + 3) :=
  (ιTensorObj K1 K2 1 3 (1 + 3) rfl).hom twoInputChainTensor

private lemma twoInputMap₁_eval (a : ℤ) :
    ((twoInputMap₁ a).f 1 ≫ phi1).hom ((K1.iCycles 1).hom x1) = a * 3 := by
  rw [twoInputMap₁, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
    ModuleCat.comp_apply]
  change phi1.hom (a • (K1.iCycles 1).hom x1) = a * 3
  simp only [map_smul, phi1_x1, smul_eq_mul]

private lemma twoInputMap₂_eval (b : ℤ) :
    ((twoInputMap₂ b).f 3 ≫ psi2).hom ((K2.iCycles 3).hom y2) = b * 3 := by
  rw [twoInputMap₂, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
    ModuleCat.comp_apply]
  change psi2.hom (b • (K2.iCycles 3).hom y2) = b * 3
  simp only [map_smul, psi2_y2, smul_eq_mul]

private lemma twoInputDesc_eval (phi : K1.X 1 ⟶ Z1) (psi : K2.X 3 ⟶ Z1) :
    (linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi psi).hom
        twoInputChainPoint =
      phi.hom ((K1.iCycles 1).hom x1) * psi.hom ((K2.iCycles 3).hom y2) := by
  have h := ConcreteCategory.congr_hom
    (ιTensorObj_comp_linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi psi)
    twoInputChainTensor
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at h
  refine h.trans ?_
  change TensorProduct.lid ℤ ℤ
      (phi.hom ((K1.iCycles 1).hom x1) ⊗ₜ[ℤ]
        psi.hom ((K2.iCycles 3).hom y2)) = _
  simp only [TensorProduct.lid_tmul, smul_eq_mul]

private lemma twoInputRight_eval (a b : ℤ) :
    ((twoInputRight a b).hom twoInputCochainPoint).hom twoInputChainPoint =
      (a * 3) * (b * 3) := by
  change (((((LHFℤ Z1).map (twoInputMap₁ a).op).f 1 ⊗ₘ
      ((LHFℤ Z1).map (twoInputMap₂ b).op).f 3) ≫ twoInputPair).hom
    (phi1 ⊗ₜ[ℤ] psi2)).hom twoInputChainPoint = _
  rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    twoInputPair, linearYonedaCochainGradedPairing_pair, linearYonedaCochainPair_tmul,
    HomologicalComplex.id_f, Category.id_comp]
  change (linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3
      ((twoInputMap₁ a).f 1 ≫ phi1) ((twoInputMap₂ b).f 3 ≫ psi2)).hom
    twoInputChainPoint = _
  rw [twoInputDesc_eval, twoInputMap₁_eval, twoInputMap₂_eval]

private lemma twoInputLeft_eval (a b : ℤ) :
    ((twoInputLeft a b).hom twoInputCochainPoint).hom twoInputChainPoint =
      (a * 3) * (b * 3) := by
  change ((((LHFℤ Z1).map (twoInputMap₃ a b).op).f (1 + 3)).hom
    (twoInputPair.hom (phi1 ⊗ₜ[ℤ] psi2))).hom twoInputChainPoint = _
  rw [twoInputPair, linearYonedaCochainGradedPairing_pair, linearYonedaCochainPair_tmul,
    HomologicalComplex.id_f, Category.id_comp]
  change ((twoInputMap₃ a b).f (1 + 3) ≫
      linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi1 psi2).hom
    twoInputChainPoint = _
  have h : ιTensorObj K1 K2 1 3 (1 + 3) rfl ≫
        ((twoInputMap₃ a b).f (1 + 3) ≫
          linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi1 psi2) =
      (((twoInputMap₁ a).f 1 ≫ phi1) ⊗ₘ
        ((twoInputMap₂ b).f 3 ≫ psi2)) ≫ muZ := by
    rw [← Category.assoc, ι_mapBifunctorMap]
    simp only [Category.assoc]
    change ((twoInputMap₁ a).f 1 ▷ K2.X 3) ≫
        (K1.X 1 ◁ (twoInputMap₂ b).f 3) ≫
        ιTensorObj K1 K2 1 3 (1 + 3) rfl ≫
        linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi1 psi2 = _
    rw [ιTensorObj_comp_linearYonedaPairingDesc,
      ← MonoidalCategory.tensorHom_def_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  have he : ((twoInputMap₃ a b).f (1 + 3) ≫
        linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi1 psi2).hom
        twoInputChainPoint =
      muZ.hom (((twoInputMap₁ a).f 1 ≫ phi1).hom ((K1.iCycles 1).hom x1) ⊗ₜ[ℤ]
        ((twoInputMap₂ b).f 3 ≫ psi2).hom ((K2.iCycles 3).hom y2)) := by
    simpa only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
      using ConcreteCategory.congr_hom h twoInputChainTensor
  refine he.trans ?_
  rw [twoInputMap₁_eval, twoInputMap₂_eval]
  change TensorProduct.lid ℤ ℤ ((a * 3) ⊗ₜ[ℤ] (b * 3)) = _
  simp only [TensorProduct.lid_tmul, smul_eq_mul]

/-- Both nonidentity input maps participate in the actual cochain square. -/
example : twoInputLeft 2 3 = twoInputRight 2 3 := by
  exact linearYonedaCochainGradedPairing_naturality ℤ (ModuleCat.{0} ℤ)
    (𝟙 (tensorObj K1 K2)) (𝟙 (tensorObj K1 K2))
    (twoInputMap₁ 2) (twoInputMap₂ 3) (twoInputMap₃ 2 3)
    (by simp only [Category.comp_id, Category.id_comp]) muZ 1 3

/-- The output-precomposition route independently reads54. -/
example : ((twoInputLeft 2 3).hom twoInputCochainPoint).hom twoInputChainPoint = 54 := by
  simpa using twoInputLeft_eval 2 3

/-- The two input-precomposition route independently reads54. -/
example : ((twoInputRight 2 3).hom twoInputCochainPoint).hom twoInputChainPoint = 54 := by
  simpa using twoInputRight_eval 2 3

/-- Omitting the first transport gives27, which differs from54. -/
example : ((twoInputRight 1 3).hom twoInputCochainPoint).hom twoInputChainPoint = 27 ∧
    ((twoInputRight 1 3).hom twoInputCochainPoint).hom twoInputChainPoint ≠ 54 := by
  have h : ((twoInputRight 1 3).hom twoInputCochainPoint).hom twoInputChainPoint = 27 := by
    simpa using twoInputRight_eval 1 3
  exact ⟨h, by rw [h]; norm_num⟩

/-- Omitting the second transport gives18, which differs from54. -/
example : ((twoInputRight 2 1).hom twoInputCochainPoint).hom twoInputChainPoint = 18 ∧
    ((twoInputRight 2 1).hom twoInputCochainPoint).hom twoInputChainPoint ≠ 54 := by
  have h : ((twoInputRight 2 1).hom twoInputCochainPoint).hom twoInputChainPoint = 18 := by
    simpa using twoInputRight_eval 2 1
  exact ⟨h, by rw [h]; norm_num⟩

/-- The cochain input is an actual nonzero pure tensor. -/
example : twoInputCochainPoint ≠ 0 := by
  intro h
  have e := twoInputRight_eval 2 3
  simp [h] at e

/-- The included pure tensor of chain cycles is also nonzero. -/
example : twoInputChainPoint ≠ 0 := by
  intro h
  have e := twoInputRight_eval 2 3
  simp [h] at e

/-!
## Evaluation through a genuinely one-sided homotopy

The tensor unit tensored with U ⊞ D is identified with U ⊞ D by its left unitor.
Here U is the rational single in degree zero, and D is the nonzero identity
complex in degrees one and zero. Projection onto U removes D and is homotopic,
but not equal, to the identity. The other endpoint is U ⊞ U; the reverse
composite removes its second summand, which has nonzero homology.

The cochains have value three on the surviving unit cycle. Their evaluation
after the cross and comparison maps is nine. The representative values are
computed before applying the cross-evaluation theorem.
-/

/- Authors of the one-sided importing client: @toskua and Codex. -/

namespace OneSided

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev U : ChainComplex C ℕ := tensorUnit C (.down ℕ)

private def DX : ℕ → C
  | 0 => Q
  | 1 => Q
  | _ + 2 => 0

private def dd : ∀ n : ℕ, DX (n + 1) ⟶ DX n
  | 0 => 𝟙 Q
  | _ + 1 => 0

private def D : ChainComplex C ℕ :=
  ChainComplex.of DX dd (fun n => by cases n <;> simp [dd])

private theorem D_d_one_zero : D.d 1 0 = 𝟙 Q := ChainComplex.of_d DX dd 0

private theorem D_d_succ_zero (n : ℕ) : D.d (n + 2) (n + 1) = 0 := by
  change ChainComplex.of.d DX dd ((n + 1) + 1) (n + 1) = 0
  rw [ChainComplex.of_d]
  rfl

private def D_contracting : _root_.Homotopy (𝟙 D) 0 := by
  refine _root_.Homotopy.mkInductive (𝟙 D) (𝟙 Q) ?_ 0 ?_ (fun n p => ⟨0, ?_⟩)
  · rw [HomologicalComplex.id_f, D_d_one_zero, Category.id_comp]
  · rw [HomologicalComplex.id_f, D_d_one_zero, Category.id_comp, zero_comp, add_zero]
  · rw [HomologicalComplex.id_f, D_d_succ_zero, zero_comp, zero_comp, zero_add]
    change (𝟙 (0 : C)) = 0
    simp

private theorem D_id_ne_zero : (𝟙 D) ≠ 0 := by
  intro h
  have hf := congrArg (fun f : D ⟶ D => f.f 0) h
  have hv := ConcreteCategory.congr_hom hf (1 : Q)
  change (1 : ℚ) = 0 at hv
  norm_num at hv

private abbrev K2 : ChainComplex C ℕ := U ⊞ D
private abbrev K3 : ChainComplex C ℕ := U ⊞ U
private abbrev T : ChainComplex C ℕ := tensorObj U K2
private abbrev e : T ≅ K2 := leftUnitor K2

private def sigma : T ⟶ U := e.hom ≫ biprod.fst U D
private def c : U ⟶ K3 := biprod.inl U U
private def a : K3 ⟶ T := biprod.fst U U ≫ biprod.inl U D ≫ e.inv

private def projector_homotopy : _root_.Homotopy
    (biprod.fst U D ≫ biprod.inl U D) (𝟙 K2) := by
  let h := (D_contracting.symm.compLeft (biprod.snd U D)).compRight (biprod.inr U D)
  simpa [Category.assoc, biprod.total] using
    (_root_.Homotopy.refl (biprod.fst U D ≫ biprod.inl U D)).add h

private def forward_homotopy : _root_.Homotopy ((sigma ≫ c) ≫ a) (𝟙 T) := by
  have h := (projector_homotopy.compLeft e.hom).compRight e.inv
  simpa [sigma, c, a, Category.assoc] using h

private theorem forward_ne_id : ((sigma ≫ c) ≫ a) ≠ 𝟙 T := by
  intro h
  have hK := congrArg (fun f : T ⟶ T => e.inv ≫ f ≫ e.hom) h
  simp [sigma, c, a, Category.assoc] at hK
  have hD := congrArg
    (fun f : K2 ⟶ K2 => biprod.inr U D ≫ f ≫ biprod.snd U D) hK
  simp [Category.assoc] at hD
  exact D_id_ne_zero hD.symm

private def reverse : K3 ⟶ K3 := (a ≫ sigma) ≫ c

private theorem reverse_eq : reverse = biprod.fst U U ≫ biprod.inl U U := by
  simp [reverse, a, sigma, c, Category.assoc]

private abbrev unitCycle : U.cycles 0 :=
  (singleObjCyclesSelfIso (.down ℕ) 0 Q).inv.hom (1 : Q)
private abbrev unitClass : U.homology 0 := (U.homologyπ 0).hom unitCycle
private abbrev unitReader : U.homology 0 ⟶ Q :=
  (singleObjHomologySelfIso (.down ℕ) 0 Q).hom

private theorem unit_reader_value : unitReader.hom unitClass = (1 : ℚ) := by
  have h := ConcreteCategory.congr_hom
    (singleObjCyclesSelfIso_inv_homologyπ (.down ℕ) 0 Q) (1 : Q)
  change unitClass = (singleObjHomologySelfIso (.down ℕ) 0 Q).inv.hom 1 at h
  rw [h]
  exact ConcreteCategory.congr_hom
    (singleObjHomologySelfIso (.down ℕ) 0 Q).inv_hom_id (1 : Q)

private def WClass : K3.homology 0 :=
  (homologyMap (biprod.inr U U) 0).hom unitClass
private def WReader : K3.homology 0 ⟶ Q :=
  homologyMap (biprod.snd U U) 0 ≫ unitReader

private theorem W_reader_value : WReader.hom WClass = (1 : ℚ) := by
  have h : homologyMap (biprod.inr U U) 0 ≫ homologyMap (biprod.snd U U) 0 =
      𝟙 (U.homology 0) := by
    rw [← homologyMap_comp, biprod.inr_snd, homologyMap_id]
  have hv := ConcreteCategory.congr_hom h unitClass
  change (homologyMap (biprod.snd U U) 0).hom WClass = unitClass at hv
  exact (congrArg unitReader.hom hv).trans unit_reader_value

private theorem reverse_kills_W : (homologyMap reverse 0).hom WClass = 0 := by
  have h : biprod.inr U U ≫ reverse = 0 := by
    rw [reverse_eq, ← Category.assoc, biprod.inr_fst, zero_comp]
  have hm : homologyMap (biprod.inr U U) 0 ≫ homologyMap reverse 0 = 0 := by
    rw [← homologyMap_comp, h, homologyMap_zero]
  exact ConcreteCategory.congr_hom hm unitClass

private theorem reverse_not_homotopic_id : ¬ Nonempty (_root_.Homotopy reverse (𝟙 K3)) := by
  rintro ⟨h⟩
  have hv := ConcreteCategory.congr_hom (h.homologyMap_eq 0) WClass
  rw [homologyMap_id] at hv
  change (homologyMap reverse 0).hom WClass = WClass at hv
  rw [reverse_kills_W] at hv
  have hr := congrArg WReader.hom hv
  rw [map_zero, W_reader_value] at hr
  norm_num at hr

private abbrev LH (K : ChainComplex C ℕ) : CochainComplex C ℕ :=
  (linearHomCochainComplexFunctor ℚ C Q).obj (op K)
private abbrev three : Q ⟶ Q := ModuleCat.ofHom ((3 : ℚ) • LinearMap.id)
private abbrev phi : U.X 0 ⟶ Q := (singleObjXSelf (.down ℕ) 0 Q).hom ≫ three

private theorem LH_U_g_zero : ((LH U).sc 0).g = 0 := by
  simp only [shortComplexFunctor_obj_g]
  change ((linearYoneda ℚ C).obj Q).map
    (((HomologicalComplex.single C (.down ℕ) 0).obj Q).d _ _).op = 0
  rw [single_obj_d]
  simp only [op_zero, Functor.map_zero]

private def zU : (LH U).cycles 0 :=
  (@asIso _ _ _ _ ((LH U).iCycles 0)
    (ShortComplex.isIso_iCycles ((LH U).sc 0) LH_U_g_zero)).inv.hom phi

private theorem iCycles_zU : ((LH U).iCycles 0).hom zU = phi :=
  ConcreteCategory.congr_hom
    (@asIso _ _ _ _ ((LH U).iCycles 0)
      (ShortComplex.isIso_iCycles ((LH U).sc 0) LH_U_g_zero)).inv_hom_id phi

private def xK2 : K2.cycles 0 := (cyclesMap (biprod.inl U D) 0).hom unitCycle
private def pull : LH U ⟶ LH K2 :=
  (linearHomCochainComplexFunctor ℚ C Q).map (biprod.fst U D).op
private def zK2 : (LH K2).cycles 0 := (cyclesMap pull 0).hom zU

private theorem phi_unit_value : phi.hom ((U.iCycles 0).hom unitCycle) = (3 : ℚ) := by
  have h := ConcreteCategory.congr_hom
    (singleObjCyclesSelfIso_inv_iCycles (.down ℕ) 0 Q) (1 : Q)
  rw [h, ModuleCat.comp_apply]
  rw [show (singleObjXSelf (.down ℕ) 0 Q).hom.hom
      ((singleObjXSelf (.down ℕ) 0 Q).inv.hom 1) = (1 : Q) from
    ConcreteCategory.congr_hom (singleObjXSelf (.down ℕ) 0 Q).inv_hom_id 1]
  change (3 : ℚ) * 1 = 3
  norm_num

private theorem eval_U_value :
    (linearHomCochainEvaluationHomology ℚ U Q 0).hom
      (((LH U).homologyπ 0).hom zU ⊗ₜ[ℚ] unitClass) = (3 : ℚ) := by
  rw [linearHomCochainEvaluationHomology_π_apply, iCycles_zU]
  exact phi_unit_value

private theorem eval_K2_value :
    (linearHomCochainEvaluationHomology ℚ K2 Q 0).hom
      (((LH K2).homologyπ 0).hom zK2 ⊗ₜ[ℚ] (K2.homologyπ 0).hom xK2) = (3 : ℚ) := by
  have hc := ConcreteCategory.congr_hom (cyclesMap_i pull 0) zU
  change ((LH K2).iCycles 0).hom zK2 = (pull.f 0).hom (((LH U).iCycles 0).hom zU) at hc
  rw [iCycles_zU] at hc
  have hx := ConcreteCategory.congr_hom (cyclesMap_i (biprod.inl U D) 0) unitCycle
  change (K2.iCycles 0).hom xK2 = ((biprod.inl U D).f 0).hom
    ((U.iCycles 0).hom unitCycle) at hx
  have hpi : (biprod.inl U D).f 0 ≫ (biprod.fst U D).f 0 = 𝟙 (U.X 0) := by
    rw [← HomologicalComplex.comp_f, biprod.inl_fst, HomologicalComplex.id_f]
  have hval := ConcreteCategory.congr_hom hpi ((U.iCycles 0).hom unitCycle)
  rw [linearHomCochainEvaluationHomology_π_apply, hc, hx]
  change ((biprod.fst U D).f 0 ≫ phi).hom
    (((biprod.inl U D).f 0).hom ((U.iCycles 0).hom unitCycle)) = 3
  rw [ModuleCat.comp_apply, hval]
  exact phi_unit_value

private abbrev mu : Q ⊗ Q ⟶ Q := ModuleCat.ofHom (TensorProduct.lid ℚ ℚ)
private abbrev input :=
  ((((LH U).homologyπ 0).hom zU ⊗ₜ[ℚ] ((LH K2).homologyπ 0).hom zK2) ⊗ₜ[ℚ]
    (unitClass ⊗ₜ[ℚ] (K2.homologyπ 0).hom xK2))

private def crossValue :
    (((LH U).homology 0 ⊗ (LH K2).homology 0) ⊗
      (U.homology 0 ⊗ K2.homology 0)) ⟶ Q :=
  (((linearYonedaCochainGradedPairing ℚ (ModuleCat.{0} ℚ) a mu).pairHomology 0 0) ⊗ₘ
    (ChainGradedPairing.pairHomology sigma
      (ChainGradedPairing.homologyDescentData sigma) 0 0 ≫ homologyMap c 0)) ≫
    linearHomCochainEvaluationHomology ℚ K3 Q 0

private theorem transported_value : crossValue.hom input = (9 : ℚ) := by
  have h := linearHomCochainCrossEvaluation_of_homotopy ℚ sigma c a
    forward_homotopy Q Q Q mu 0 0
  have hv := ConcreteCategory.congr_hom h input
  refine hv.trans ?_
  simp only [ModuleCat.comp_apply, tensorμ,
    ModuleCat.MonoidalCategory.associator_hom_apply,
    ModuleCat.MonoidalCategory.associator_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul]
  rw [eval_U_value, eval_K2_value]
  change TensorProduct.lid ℚ ℚ ((3 : ℚ) ⊗ₜ[ℚ] (3 : ℚ)) = 9
  rw [TensorProduct.lid_tmul]
  norm_num

example : (𝟙 D) ≠ 0 := D_id_ne_zero

example : _root_.Homotopy ((sigma ≫ c) ≫ a) (𝟙 T) := forward_homotopy

example : ((sigma ≫ c) ≫ a) ≠ 𝟙 T := forward_ne_id

example : WReader.hom WClass = (1 : ℚ) := W_reader_value

example : (homologyMap reverse 0).hom WClass = 0 := reverse_kills_W

example : ¬ Nonempty (_root_.Homotopy reverse (𝟙 K3)) := reverse_not_homotopic_id

example : crossValue.hom input = (9 : ℚ) := transported_value

example : crossValue.hom input ≠ 0 := by rw [transported_value]; norm_num

end OneSided

end HomologicalComplex

end
