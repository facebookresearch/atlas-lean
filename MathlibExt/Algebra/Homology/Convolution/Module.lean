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

public import MathlibExt.Algebra.Homology.Convolution.Differential
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# R-linear twisting complexes over an abstract coefficient category

For cochain complexes in an R-linear monoidal category, their homogeneous
cochains form native R-modules. The original raw twisted differential is
R-linear. Its earned square-zero equation constructs a complex of these
R-modules without requiring objects of the coefficient category to be types.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CochainComplex.Convolution

variable {R : Type w} [CommRing R] {V : Type u} [Category.{v} V]
  [Preadditive V] [HasZeroObject V] [Linear R V]
  [MonoidalCategory V] [MonoidalPreadditive V] [MonoidalLinear R V]
  {C A : CochainComplex V ℤ}
  [∀ (X Y : GradedObject ℤ V), GradedObject.HasTensor X Y]
  [∀ (X : V), PreservesColimit (Functor.empty.{0} V) ((curriedTensor V).obj X)]
  [∀ (X : V), PreservesColimit (Functor.empty.{0} V) ((curriedTensor V).flip.obj X)]
  [∀ (W X Y Z : GradedObject ℤ V), GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ (X Y Z : GradedObject ℤ V), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject ℤ V), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [MonObj A] [ComonObj C]

/-- The generic raw differential is additive. -/
theorem twistedDifferential_add {n : ℤ}
    (τ : HomComplex.Cochain C A 1)
    (f g : HomComplex.Cochain C A n) :
    twistedDifferential τ (f + g) =
      twistedDifferential τ f + twistedDifferential τ g := by
  unfold twistedDifferential
  rw [HomComplex.δ_add, conv_add_right, conv_add_left]
  have hcast_add : ∀ {a b : ℤ} (hab : a = b)
      (x y : HomComplex.Cochain C A a),
      cast (congrArg (HomComplex.Cochain C A) hab) (x + y) =
        cast (congrArg (HomComplex.Cochain C A) hab) x +
          cast (congrArg (HomComplex.Cochain C A) hab) y := by
    intro a b hab x y
    cases hab
    rfl
  rw [hcast_add (add_comm 1 n), smul_add]
  abel

/-- Its R-linearity follows from native δ and generic convolution linearity. -/
theorem twistedDifferential_smul {n : ℤ} (k : R)
    (τ : HomComplex.Cochain C A 1) (f : HomComplex.Cochain C A n) :
    twistedDifferential τ (k • f) = k • twistedDifferential τ f := by
  unfold twistedDifferential
  rw [HomComplex.δ_smul n (n + 1) k f, conv_smul_right_R k τ f, conv_smul_left_R k f τ]
  have hcast_smul : ∀ {a b : ℤ} (hab : a = b)
      (x : HomComplex.Cochain C A a),
      cast (congrArg (HomComplex.Cochain C A) hab) (k • x) =
        k • cast (congrArg (HomComplex.Cochain C A) hab) x := by
    intro a b hab x
    cases hab
    rfl
  have hcommC : ∀ (X : HomComplex.Cochain C A (n + 1)),
      n.negOnePow • (k • X) = k • (n.negOnePow • X) := by
    intro X
    exact smul_comm _ _ _
  rw [hcast_smul (add_comm (1 : ℤ) n) (conv τ f), smul_sub, smul_add, hcommC]

/-- The raw successor operator as an actual R-linear map. -/
noncomputable def twistedDifferentialLinear
    (τ : HomComplex.Cochain C A 1) (n m : ℤ) :
    HomComplex.Cochain C A n →ₗ[R] HomComplex.Cochain C A m where
  toFun f :=
    if h : n + 1 = m then
      cast (congrArg (HomComplex.Cochain C A) h) (twistedDifferential τ f)
    else 0
  map_add' := by
    intro f g
    by_cases h : n + 1 = m
    · simp only [dite_eq_left h, twistedDifferential_add]
      cases h
      rfl
    · simp only [dite_eq_right h, add_zero]
  map_smul' := by
    intro k f
    by_cases h : n + 1 = m
    · simp only [dite_eq_left h, twistedDifferential_smul]
      cases h
      rfl
    · simp only [dite_eq_right h, smul_zero]

/-- The actual R-linear twisted complex, with the original cochain R-modules.
The source MC equation is the only square-zero premise. -/
def twistedHomComplexModule (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (HomComplex.Cochain C A n)
  d n m := ModuleCat.ofHom (twistedDifferentialLinear τ n m)
  shape n m hnm := by
    have h : ¬ n + 1 = m := by simpa [ComplexShape.up_Rel] using hnm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change twistedDifferentialLinear τ n m f = 0
    simp only [twistedDifferentialLinear, dite_eq_right h]
  d_comp_d' n m k hij hjk := by
    have h₁ : n + 1 = m := by simpa [ComplexShape.up_Rel] using hij
    have h₂ : m + 1 = k := by simpa [ComplexShape.up_Rel] using hjk
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change twistedDifferentialLinear τ m k (twistedDifferentialLinear τ n m f) = 0
    simp only [twistedDifferentialLinear, dite_eq_left h₁, dite_eq_left h₂]
    cases h₁
    cases h₂
    exact twistedDifferential_sq_zero τ f hMC

/-- Its term is the native R-module of homogeneous cochains. -/
@[simp]
theorem twistedHomComplexModule_X (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) (n : ℤ) :
    (twistedHomComplexModule τ hMC).X n =
      ModuleCat.of R (HomComplex.Cochain C A n) := rfl

/-- Its actual differential is the raw operator in the successor degree,
and zero in every other degree. -/
@[simp]
theorem twistedHomComplexModule_d_apply (τ : HomComplex.Cochain C A 1)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) (n m : ℤ)
    (f : HomComplex.Cochain C A n) :
    ((twistedHomComplexModule τ hMC).d n m) f =
      (if h : n + 1 = m then
        cast (congrArg (HomComplex.Cochain C A) h) (twistedDifferential τ f)
      else 0) := rfl

end CochainComplex.Convolution
