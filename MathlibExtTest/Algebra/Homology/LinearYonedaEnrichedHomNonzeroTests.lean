/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.HomComplex.HomotopyFunctor
import MathlibExt.Algebra.Homology.LinearYonedaCochainPairingAssociativity
import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.LinearYonedaPairing
import MathlibExt.CategoryTheory.Linear.Yoneda.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.Ring

/-!
# Nonzero linear Yoneda and enriched Hom computations

The integer module category has object universe 1 and morphism universe 0. Its unbounded
matrix complex has terms ℤ² and differential (x,y) ↦ (2y,0) only from degree 0 to 1.
Swapping source coordinates and shearing target coordinates detect the contravariant order
of the enriched Hom maps. Projection onto the first coordinate has Hom differential -2
on the second basis vector. A genuine nonzero null-homotopic map also detects the opposite
signs in the precomposition and postcomposition Hom homotopies.

For nonnegative integer complexes, the tensor/Yoneda pairing evaluates to 90 on the actual
(2,3) tensor generator with coefficient maps 3 and 5. A coefficient square with maps 2,3,6
gives 540, and the odd right differential gives -180. The same coefficient maps are tested
against the Alexander–Whitney pairing of a constant simplicial module.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
open scoped TensorProduct

noncomputable section

namespace MathlibExtTest.LinearYonedaEnrichedHom

private abbrev C := ModuleCat.{0} ℤ
private abbrev V : C := ModuleCat.of ℤ (ℤ × ℤ)
private abbrev A : C := ModuleCat.of ℤ ℤ

local instance instLinearModuleCatForYonedaClient : Linear ℤ C := ModuleCat.Algebra.instLinear

private def differential : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x => (2 * x.2, 0)
    map_add' := by intro x y; ext <;> simp [mul_add]
    map_smul' := by intro r x; ext <;> simp [smul_eq_mul] <;> ring }

private def projection : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x => (x.1, 0)
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; ext <;> simp }

private def swap : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x => (x.2, x.1)
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; rfl }

private def shear : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x => (x.1 + x.2, x.2)
    map_add' := by intro x y; ext <;> simp <;> ring
    map_smul' := by intro r x; ext <;> simp [smul_eq_mul, mul_add] }

private def lowering : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x => (0, x.1)
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; ext <;> simp }

private def matrixComplex : CochainComplex C ℤ where
  X _ := V
  d i j := if i = 0 ∧ j = 1 then differential else 0
  shape i j hij := by
    change (if i = 0 ∧ j = 1 then differential else 0) = 0
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact (hij rfl).elim
    · rfl
  d_comp_d' i j k _ _ := by
    change (if i = 0 ∧ j = 1 then differential else 0) ≫
      (if j = 0 ∧ k = 1 then differential else 0) = 0
    split_ifs <;> simp_all

private def zeroComplex : CochainComplex C ℤ where
  X _ := V
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private def sourceSwap : zeroComplex ⟶ zeroComplex where
  f _ := swap
  comm' _ _ _ := by simp [zeroComplex]

private def sourceProjection : zeroComplex ⟶ zeroComplex where
  f _ := projection
  comm' _ _ _ := by simp [zeroComplex]

private def targetShear : matrixComplex ⟶ matrixComplex where
  f _ := shear
  comm' i j _ := by
    by_cases h : i = 0 ∧ j = 1
    · change shear ≫ (if i = 0 ∧ j = 1 then differential else 0) =
        (if i = 0 ∧ j = 1 then differential else 0) ≫ shear
      rw [if_pos h]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (2 * x.2, 0) = (2 * x.2 + 0, 0)
      simp
    · simp [matrixComplex, h]

private def identityFamily : Cochain zeroComplex matrixComplex 0 :=
  Cochain.mk fun _ _ _ => 𝟙 V

private def projectionFamily : Cochain matrixComplex matrixComplex 0 :=
  Cochain.mk fun _ _ _ => projection

private def degreeOneFamily : Cochain matrixComplex matrixComplex 1 :=
  Cochain.mk fun _ _ _ => 𝟙 V

example : (matrixComplex.d 0 1).hom (0, 1) = (2, 0) := rfl

example :
    ((((linearComplex ℤ matrixComplex matrixComplex).d 0 1).hom projectionFamily).v
      0 1 rfl).hom (0, 1) = (-2, 0) := by
  change ((δ 0 1 projectionFamily).v 0 1 rfl).hom (0, 1) = (-2, 0)
  rw [δ_v 0 1 rfl projectionFamily 0 1 rfl 0 1 rfl rfl]
  change ((0, 0) + (1 : ℤ).negOnePow • ((2, 0) : ℤ × ℤ)) = (-2, 0)
  norm_num

example :
    ((((linearComplex ℤ matrixComplex matrixComplex).d 0 1).hom projectionFamily).v
      0 1 rfl).hom (0, 1) ≠ (2, 0) := by
  change ((δ 0 1 projectionFamily).v 0 1 rfl).hom (0, 1) ≠ (2, 0)
  rw [δ_v 0 1 rfl projectionFamily 0 1 rfl 0 1 rfl rfl]
  change ((0, 0) + (1 : ℤ).negOnePow • ((2, 0) : ℤ × ℤ)) ≠ (2, 0)
  norm_num

example :
    ((((linearComplexMap ℤ sourceSwap targetShear).f 0).hom identityFamily).v
      0 0 rfl).hom (1, 0) = (1, 1) := by
  change ((mapLinearOver ℤ sourceSwap targetShear 0 identityFamily).v 0 0 rfl).hom
    (1, 0) = (1, 1)
  rw [mapLinearOver_v]
  rfl

example : (shear ≫ swap).hom (1, 0) = (0, 1) := rfl

example : (swap ≫ shear).hom (1, 0) ≠ (shear ≫ swap).hom (1, 0) := by
  change ((1, 1) : ℤ × ℤ) ≠ (0, 1)
  norm_num

example :
    ((((linearComplexMap ℤ sourceSwap targetShear ≫
      linearComplexMap ℤ sourceProjection targetShear).f 0).hom identityFamily).v
      0 0 rfl).hom (1, 0) = (2, 1) := by
  rw [linearComplexMap_comp]
  change ((mapLinearOver ℤ (sourceProjection ≫ sourceSwap)
    (targetShear ≫ targetShear) 0 identityFamily).v 0 0 rfl).hom (1, 0) = (2, 1)
  rw [mapLinearOver_v]
  rfl

example :
    ((((linearComplexMap ℤ (sourceSwap ≫ sourceProjection)
      (targetShear ≫ targetShear)).f 0).hom identityFamily).v
      0 0 rfl).hom (1, 0) = (0, 0) := by
  change ((mapLinearOver ℤ (sourceSwap ≫ sourceProjection)
    (targetShear ≫ targetShear) 0 identityFamily).v 0 0 rfl).hom (1, 0) = (0, 0)
  rw [mapLinearOver_v]
  rfl

example :
    ((((linearComplexMap ℤ sourceSwap targetShear).f 1).hom
      (((linearComplex ℤ zeroComplex matrixComplex).d 0 1).hom identityFamily)).v
      0 1 rfl).hom (1, 0) = (2, 0) := by
  change ((mapLinearOver ℤ sourceSwap targetShear 1 (δ 0 1 identityFamily)).v
    0 1 rfl).hom (1, 0) = (2, 0)
  rw [mapLinearOver_v, δ_v 0 1 rfl identityFamily 0 1 rfl 0 1 rfl rfl]
  change ((2, 0) : ℤ × ℤ) = (2, 0)
  rfl

example :
    ((((linearComplex ℤ zeroComplex matrixComplex).d 0 1).hom
      (((linearComplexMap ℤ sourceSwap targetShear).f 0).hom identityFamily)).v
      0 1 rfl).hom (1, 0) = (2, 0) := by
  change ((δ 0 1 (mapLinearOver ℤ sourceSwap targetShear 0 identityFamily)).v
    0 1 rfl).hom (1, 0) = (2, 0)
  rw [← mapLinearOver_δ ℤ sourceSwap targetShear]
  rw [mapLinearOver_v, δ_v 0 1 rfl identityFamily 0 1 rfl 0 1 rfl rfl]
  change ((2, 0) : ℤ × ℤ) = (2, 0)
  rfl

private def homotopyData (i j : ℤ) (_ : (ComplexShape.up ℤ).Rel j i) :
    matrixComplex.X i ⟶ matrixComplex.X j :=
  if i = 1 then lowering else 0

private def nullMap : matrixComplex ⟶ matrixComplex :=
  Homotopy.nullHomotopicMap' homotopyData

private def actualHomotopy : Homotopy nullMap 0 := Homotopy.nullHomotopy' homotopyData

private lemma actualHomotopy_component :
    (Cochain.ofHomotopy actualHomotopy).v 1 0 (by decide) = lowering := by
  simp [Cochain.ofHomotopy, Cochain.mk, Cochain.v, actualHomotopy,
    Homotopy.nullHomotopy', Homotopy.nullHomotopy, homotopyData, ComplexShape.up_Rel] <;> rfl

example : (nullMap.f 1).hom (1, 0) = (2, 0) := by
  dsimp only [nullMap]
  rw [Homotopy.nullHomotopicMap'_f (by simp : (ComplexShape.up ℤ).Rel 0 1)
    (by simp : (ComplexShape.up ℤ).Rel 1 2) homotopyData]
  change ((2, 0) : ℤ × ℤ) = (2, 0)
  rfl

example :
    ((((linearPostHomotopyCochain ℤ matrixComplex actualHomotopy).v
      1 0 (by decide)).hom degreeOneFamily).v 0 0 rfl).hom (1, 0) = (0, 1) := by
  change ((degreeOneFamily.comp (Cochain.ofHomotopy actualHomotopy) (by decide)).v
    0 0 rfl).hom (1, 0) = (0, 1)
  rw [Cochain.comp_v _ _ (by decide) 0 1 0 rfl (by decide)]
  rw [show degreeOneFamily.v 0 1 rfl = 𝟙 V from rfl,
    actualHomotopy_component]
  rfl

example :
    ((((linearPreHomotopyCochain ℤ actualHomotopy matrixComplex).v
      1 0 (by decide)).hom degreeOneFamily).v 1 1 rfl).hom (1, 0) = (0, -1) := by
  change (((1 : ℤ).negOnePow •
    (Cochain.ofHomotopy actualHomotopy).comp degreeOneFamily (by decide)).v
      1 1 rfl).hom (1, 0) = (0, -1)
  letI instIntLinearForHomotopy : Linear ℤ C := Linear.preadditiveIntLinear
  rw [Cochain.units_smul_v, Cochain.comp_v _ _ (by decide) 1 0 1 (by decide) rfl]
  rw [actualHomotopy_component, show degreeOneFamily.v 0 1 rfl = 𝟙 V from rfl]
  change ((1 : ℤ).negOnePow • lowering).hom (1, 0) = (0, -1)
  simp only [Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one,
    neg_one_zsmul, ModuleCat.hom_neg, LinearMap.neg_apply]
  change -((0, 1) : ℤ × ℤ) = (0, -1)
  rfl

example :
    linearHomotopyPrecomp ℤ nullMap = linearHomotopyPrecomp ℤ
      (0 : matrixComplex ⟶ matrixComplex) :=
  linearHomotopyPrecomp_eq_of_homotopy ℤ actualHomotopy

example : PreservesLimitsOfSize.{0, 0} ((linearYoneda ℤ C).obj V) := inferInstance

private def coefficient (r : ℤ) : A ⟶ A :=
  ModuleCat.ofHom (r • LinearMap.id)

private lemma coefficient_apply (r x : ℤ) : (coefficient r).hom x = r * x := by
  change r • x = r * x
  exact smul_eq_mul r x

private def natComplex : ChainComplex C ℕ where
  X _ := A
  d i j := if i = 1 ∧ j = 0 then coefficient 2 else 0
  shape i j hij := by
    change (if i = 1 ∧ j = 0 then coefficient 2 else 0) = 0
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact (hij rfl).elim
    · rfl
  d_comp_d' i j k _ _ := by
    change (if i = 1 ∧ j = 0 then coefficient 2 else 0) ≫
      (if j = 1 ∧ k = 0 then coefficient 2 else 0) = 0
    split_ifs <;> simp_all

private abbrev T := HomologicalComplex.tensorObj natComplex natComplex
private def mu : A ⊗ A ⟶ A := (λ_ A).hom

private def tensorWord (p q : ℕ) : T.X (p + q) :=
  (ιTensorObj natComplex natComplex p q (p + q) rfl).hom
    ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ))

private def pairCoefficient (p q : ℕ) : T.X (p + q) ⟶ A :=
  (linearYonedaCochainPair ℤ C (K₁ := natComplex) (K₂ := natComplex) (𝟙 T) mu p q).hom
    (coefficient 3 ⊗ₜ[ℤ] coefficient 5)

private lemma pairCoefficient_value (p q : ℕ) :
    (pairCoefficient p q).hom (tensorWord p q) = 90 := by
  have h := ιTensorObj_comp_linearYonedaPairingDesc
    (K₁ := natComplex) (K₂ := natComplex) C mu p q
    (coefficient 3) (coefficient 5)
  change (ιTensorObj natComplex natComplex p q (p + q) rfl ≫
    linearYonedaPairingDesc C mu p q (coefficient 3) (coefficient 5)).hom
      ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) = 90
  rw [h]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom,
    TensorProduct.map_tmul, coefficient_apply]
  change (λ_ A).hom ((6 : ℤ) ⊗ₜ[ℤ] (15 : ℤ)) = 90
  rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  norm_num

example : (pairCoefficient 0 0).hom (tensorWord 0 0) = 90 := pairCoefficient_value 0 0
example : (pairCoefficient 1 0).hom (tensorWord 1 0) = 90 := pairCoefficient_value 1 0

example : pairCoefficient 1 0 ≠ 0 := by
  intro h
  have hv := pairCoefficient_value 1 0
  rw [h] at hv
  norm_num at hv

private lemma coefficientSquare :
    (coefficient 2 ⊗ₘ coefficient 3) ≫ mu = mu ≫ coefficient 6 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom,
    TensorProduct.map_tmul, coefficient_apply]
  change (λ_ A).hom ((2 * x) ⊗ₜ[ℤ] (3 * y)) =
    6 * ((λ_ A).hom (x ⊗ₜ[ℤ] y))
  rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  change (2 * x) * (3 * y) = 6 * (x * y)
  ring

private def targetComparison := linearYonedaCochainComparison ℤ C (𝟙 T) (coefficient 6)

private lemma targetComparison_value :
    ((targetComparison.f 1).hom (pairCoefficient 1 0)).hom (tensorWord 1 0) = 540 := by
  dsimp only [targetComparison]
  rw [linearYonedaCochainComparison_f_apply]
  simp only [HomologicalComplex.id_f, Category.id_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [coefficient_apply, pairCoefficient_value]
  norm_num

example :
    ((targetComparison.f 1).hom (pairCoefficient 1 0)).hom (tensorWord 1 0) = 540 :=
  targetComparison_value

private lemma targetComparison_eq :
    targetComparison = ((linearHomCochainComplexBifunctor ℤ C).map
      (coefficient 6)).app (Opposite.op T) := by
  dsimp only [targetComparison, linearYonedaCochainComparison]
  rw [show (𝟙 T).op = 𝟙 (Opposite.op T) from rfl,
    (linearHomCochainComplexFunctor ℤ C A).map_id (Opposite.op T)]
  exact Category.id_comp _

example :
    ((((((linearHomCochainComplexBifunctor ℤ C).map (coefficient 2)).app
      (Opposite.op natComplex)).f 1 ⊗ₘ
      (((linearHomCochainComplexBifunctor ℤ C).map (coefficient 3)).app
        (Opposite.op natComplex)).f 0) ≫
      linearYonedaCochainPair ℤ C (𝟙 T) mu 1 0).hom
        (coefficient 3 ⊗ₜ[ℤ] coefficient 5)).hom (tensorWord 1 0) = 540 := by
  have h := ConcreteCategory.congr_hom
    (linearYonedaCochainPair_coefficient_naturality ℤ C (𝟙 T)
      (coefficient 2) (coefficient 3) (coefficient 6) mu mu coefficientSquare 1 0)
    (coefficient 3 ⊗ₜ[ℤ] coefficient 5)
  have hv := congrArg (fun f : T.X 1 ⟶ A => f.hom (tensorWord 1 0)) h
  calc
    _ = ((linearYonedaCochainPair ℤ C (𝟙 T) mu 1 0 ≫
        (((linearHomCochainComplexBifunctor ℤ C).map (coefficient 6)).app
          (Opposite.op T)).f 1).hom (coefficient 3 ⊗ₜ[ℤ] coefficient 5)).hom
          (tensorWord 1 0) := hv.symm
    _ = 540 := by
      change (((((linearHomCochainComplexBifunctor ℤ C).map (coefficient 6)).app
        (Opposite.op T)).f 1).hom (pairCoefficient 1 0)).hom (tensorWord 1 0) = 540
      rw [← targetComparison_eq]
      exact targetComparison_value

private lemma inclusion_pairCoefficient (p q : ℕ) :
    ιTensorObj natComplex natComplex p q (p + q) rfl ≫ pairCoefficient p q =
      (coefficient 3 ⊗ₘ coefficient 5) ≫ mu := by
  change ιTensorObj natComplex natComplex p q (p + q) rfl ≫
    linearYonedaPairingDesc C mu p q (coefficient 3) (coefficient 5) = _
  exact ιTensorObj_comp_linearYonedaPairingDesc (K₁ := natComplex) (K₂ := natComplex)
    C mu p q (coefficient 3) (coefficient 5)

private lemma otherCut_pairCoefficient :
    ιTensorObj natComplex natComplex 0 1 1 rfl ≫ pairCoefficient 1 0 = 0 := by
  change ιTensorObj natComplex natComplex 0 1 1 rfl ≫
    linearYonedaPairingDesc C mu 1 0 (coefficient 3) (coefficient 5) = 0
  exact ιTensorObj_comp_linearYonedaPairingDesc_of_ne_left
    (K₁ := natComplex) (K₂ := natComplex) C mu 1 0 0 1 rfl
    (coefficient 3) (coefficient 5) (by decide)

private lemma oddRightDifferential_value :
    (T.d 2 1 ≫ pairCoefficient 1 0).hom (tensorWord 1 1) = -180 := by
  have hd : ιTensorObj natComplex natComplex 1 1 2 rfl ≫ T.d 2 1 =
      ((coefficient 2 ⊗ₘ 𝟙 A) ≫ ιTensorObj natComplex natComplex 0 1 1 rfl) -
        ((𝟙 A ⊗ₘ coefficient 2) ≫ ιTensorObj natComplex natComplex 1 0 1 rfl) := by
    have h := ιTensorObj_comp_d_down_nat natComplex natComplex 1 1 1 rfl
    change ιTensorObj natComplex natComplex 1 1 2 rfl ≫ T.d 2 1 =
      ((coefficient 2 ⊗ₘ 𝟙 A) ≫ ιTensorObj natComplex natComplex 0 1 1 rfl) +
        (-1 : ℤ) • ((𝟙 A ⊗ₘ coefficient 2) ≫
          ιTensorObj natComplex natComplex 1 0 1 rfl) at h
    simpa only [neg_one_zsmul, sub_eq_add_neg] using h
  have hleft : ((coefficient 2 ⊗ₘ 𝟙 A) ≫
      ιTensorObj natComplex natComplex 0 1 1 rfl) ≫ pairCoefficient 1 0 = 0 := by
    calc
      _ = (coefficient 2 ⊗ₘ 𝟙 A) ≫
          (ιTensorObj natComplex natComplex 0 1 1 rfl ≫ pairCoefficient 1 0) :=
        Category.assoc _ _ _
      _ = (coefficient 2 ⊗ₘ 𝟙 A) ≫ 0 :=
        congrArg (fun f : A ⊗ A ⟶ A => (coefficient 2 ⊗ₘ 𝟙 A) ≫ f)
          otherCut_pairCoefficient
      _ = 0 := Limits.comp_zero
  have hright : ((𝟙 A ⊗ₘ coefficient 2) ≫
      ιTensorObj natComplex natComplex 1 0 1 rfl) ≫ pairCoefficient 1 0 =
        (𝟙 A ⊗ₘ coefficient 2) ≫ ((coefficient 3 ⊗ₘ coefficient 5) ≫ mu) := by
    exact (Category.assoc _ _ _).trans
      (congrArg (fun f : A ⊗ A ⟶ A => (𝟙 A ⊗ₘ coefficient 2) ≫ f)
        (inclusion_pairCoefficient 1 0))
  have hc := congrArg (fun f : A ⊗ A ⟶ T.X 1 => f ≫ pairCoefficient 1 0) hd
  rw [Preadditive.sub_comp, hleft, hright, zero_sub] at hc
  change ((ιTensorObj natComplex natComplex 1 1 2 rfl ≫ T.d 2 1) ≫
    pairCoefficient 1 0).hom ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) = -180
  calc
    _ = (-((𝟙 A ⊗ₘ coefficient 2) ≫
        ((coefficient 3 ⊗ₘ coefficient 5) ≫ mu))).hom
        ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) :=
      congrArg (fun f : A ⊗ A ⟶ A => f.hom ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ))) hc
    _ = -180 := by
      simp only [ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, ModuleCat.hom_tensorHom, TensorProduct.map_tmul,
        ModuleCat.hom_id, LinearMap.id_apply, coefficient_apply]
      change -((λ_ A).hom ((6 : ℤ) ⊗ₜ[ℤ] (30 : ℤ))) = -180
      rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
      norm_num

example :
    ((((linearHomCochainComplexFunctor ℤ C A).obj (Opposite.op T)).d 1 2).hom
      (pairCoefficient 1 0)).hom (tensorWord 1 1) = -180 := by
  change (T.d 2 1 ≫ pairCoefficient 1 0).hom (tensorWord 1 1) = -180
  exact oddRightDifferential_value

example :
    (T.d 2 1 ≫ pairCoefficient 1 0).hom (tensorWord 1 1) ≠ 180 := by
  rw [oddRightDifferential_value]
  norm_num

example :
    (((linearYonedaCochainGradedPairing ℤ C (𝟙 T) mu).pair 1 0).hom
      (coefficient 3 ⊗ₜ[ℤ] coefficient 5)).hom (tensorWord 1 0) = 90 := by
  rw [linearYonedaCochainGradedPairing_pair]
  exact pairCoefficient_value 1 0

private def constantSimplex : SimplicialObject C := (Functor.const _).obj A

example :
    (AlgebraicTopology.AlexanderWhitney.alternatingComponent constantSimplex constantSimplex 1 ≫
      linearYonedaPairingDesc C mu 1 0 (coefficient 3) (coefficient 5)).hom
        ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) = 90 := by
  rw [AlgebraicTopology.AlexanderWhitney.alternatingComponent_comp_linearYonedaPairingDesc
    constantSimplex constantSimplex mu 1 0 (coefficient 3) (coefficient 5)]
  change ((𝟙 A ⊗ₘ 𝟙 A) ≫ (coefficient 3 ⊗ₘ coefficient 5) ≫ mu).hom
    ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) = 90
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom,
    TensorProduct.map_tmul, ModuleCat.hom_id, LinearMap.id_apply, coefficient_apply]
  change (λ_ A).hom ((6 : ℤ) ⊗ₜ[ℤ] (15 : ℤ)) = 90
  rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  norm_num

end MathlibExtTest.LinearYonedaEnrichedHom
