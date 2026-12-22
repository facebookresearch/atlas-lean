/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.CofinalIntegerProductTailFunctorNaturality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.LinearAlgebra.Span.Basic
meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.NormNum

/-!
# Polynomial tensoring and non-preserved countable product comparisons

The native additive functor tensors integer modules by `ℤ[X]`. Every
element in the image of its countable-product comparison has a uniform
bound on the polynomial degrees of its coordinates. The actual product
of the columns `X^n` violates this bound, so the comparison is not epi
and the functor does not preserve this countable product.

The same functor gives a nonzero original cofinal-tail coordinate. Its
scalar-two coefficient square is earned by the full comparison API,
and the corresponding coordinate computes `2 • X` and coefficient `2`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped TensorProduct

namespace PolynomialTensorProductTailComparisonTests

abbrev Poly := Polynomial ℤ
abbrev Z : ModuleCat ℤ := ModuleCat.of ℤ ℤ
abbrev G : ModuleCat ℤ := ModuleCat.of ℤ Poly
abbrev H : ModuleCat ℤ ⥤ ModuleCat ℤ := tensorLeft G

/-- Additivity is supplied by the native tensoring functor. -/
theorem tensorFunctor_additive : H.Additive := by infer_instance

abbrev P : ModuleCat ℤ := ∏ᶜ fun _ : ℕ => Z
abbrev Q : ModuleCat ℤ := ∏ᶜ fun _ : ℕ => H.obj Z
abbrev comparison : H.obj P ⟶ Q := piComparison H (fun _ : ℕ => Z)

local notation "π" n => Pi.π (fun _ : ℕ => Z) n
local notation "πH" n => Pi.π (fun _ : ℕ => H.obj Z) n

/-- The polynomial reader is the original product projection followed by the native unitor. -/
def reader (n : ℕ) : H.obj P ⟶ G := comparison ≫ πH n ≫ (ρ_ G).hom

/-- A pure tensor retains the original integral coordinate as its polynomial scalar. -/
theorem reader_tmul (n : ℕ) (p : Poly) (y : P) :
    reader n (p ⊗ₜ[ℤ] y) = (π n y) • p := by
  have h : comparison ≫ πH n = H.map (π n) :=
    piComparison_comp_π H (fun _ : ℕ => Z) n
  change (ρ_ G).hom ((comparison ≫ πH n) (p ⊗ₜ[ℤ] y)) = _
  rw [h]
  change (ρ_ G).hom ((G ◁ π n) (p ⊗ₜ[ℤ] y)) = _
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply]

/-- Every source tensor has uniformly vanishing high coefficients in all coordinates. -/
theorem comparison_image_uniform_bound (x : H.obj P) :
    ∃ B : ℕ, ∀ m n : ℕ, B ≤ n → (reader m x).coeff n = 0 := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · refine ⟨0, ?_⟩
    intro m n hn
    change ((reader m).hom 0).coeff n = 0
    rw [map_zero, Polynomial.coeff_zero]
  · intro p y
    refine ⟨p.natDegree + 1, ?_⟩
    intro m n hn
    have hp : p.natDegree < n := lt_of_lt_of_le (Nat.lt_succ_self _) hn
    rw [reader_tmul, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_eq_zero_of_natDegree_lt hp, smul_zero]
  · intro x y hx hy
    obtain ⟨B, hB⟩ := hx
    obtain ⟨C, hC⟩ := hy
    refine ⟨max B C, ?_⟩
    intro m n hn
    change ((reader m).hom (x + y)).coeff n = 0
    rw [map_add, Polynomial.coeff_add, hB m n (le_trans (le_max_left _ _) hn),
      hC m n (le_trans (le_max_right _ _) hn), add_zero]

/-- These are actual native unit columns with polynomial `X^n`. -/
def powerColumn (n : ℕ) : Z ⟶ H.obj Z :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ Poly (Polynomial.X ^ n)) ≫ (ρ_ G).inv

/-- The actual product of the unbounded polynomial unit columns. -/
def powerProduct : Z ⟶ Q := Pi.lift powerColumn

def powerVector : Q := powerProduct (1 : ℤ)

/-- The original projection of each column recovers its native polynomial unit map. -/
theorem powerProduct_reader (n : ℕ) :
    powerProduct ≫ πH n ≫ (ρ_ G).hom =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ Poly (Polynomial.X ^ n)) := by
  rw [← Category.assoc, powerProduct, Pi.lift_comp_π, powerColumn,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual product vector reads `X^n` in its original coordinate. -/
theorem powerVector_reader (n : ℕ) :
    (ρ_ G).hom (πH n powerVector) = Polynomial.X ^ n := by
  change (powerProduct ≫ πH n ≫ (ρ_ G).hom) (1 : ℤ) = _
  rw [powerProduct_reader, LinearMap.toSpanSingleton_apply_one]

/-- Its diagonal polynomial coefficient is nonzero at every original coordinate. -/
theorem powerVector_coefficient (n : ℕ) :
    ((ρ_ G).hom (πH n powerVector)).coeff n = 1 := by
  rw [powerVector_reader, Polynomial.coeff_X_pow_self]

/-- The native tensor-product comparison is not epi for this actual countable product. -/
theorem comparison_not_epi : ¬ Epi comparison := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective comparison).1 h powerVector
  obtain ⟨B, hB⟩ := comparison_image_uniform_bound x
  have hz := hB B B le_rfl
  change ((ρ_ G).hom (πH B (comparison x))).coeff B = 0 at hz
  rw [hx, powerVector_coefficient] at hz
  norm_num at hz

/-- Polynomial tensoring fails to preserve this original countable product. -/
theorem tensorFunctor_not_preserves_product :
    ¬ PreservesLimit (Discrete.functor (fun _ : ℕ => Z)) H := by
  intro h
  letI : PreservesLimit (Discrete.functor (fun _ : ℕ => Z)) H := h
  haveI : IsIso comparison := by
    change IsIso (piComparison H (fun _ : ℕ => Z))
    infer_instance
  exact comparison_not_epi (inferInstance : Epi comparison)

/-- The original constant integral product unit. -/
def sourceUnit : Z ⟶ P := Pi.lift (fun _ => 𝟙 Z)

def sourcePoint : P := sourceUnit (1 : ℤ)

theorem sourcePoint_coordinate (n : ℕ) : π n sourcePoint = 1 := by
  have h : sourceUnit ≫ π n = 𝟙 Z := Pi.lift_comp_π (fun _ => 𝟙 Z) n
  exact congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) h

/-- The actual product comparison has a nonzero polynomial coordinate. -/
theorem comparison_reader_X (n : ℕ) :
    reader n (Polynomial.X ⊗ₜ[ℤ] sourcePoint) = Polynomial.X := by
  rw [reader_tmul, sourcePoint_coordinate, one_smul]

theorem comparison_reader_X_coefficient_one (n : ℕ) :
    (reader n (Polynomial.X ⊗ₜ[ℤ] sourcePoint)).coeff 1 = 1 := by
  rw [comparison_reader_X, Polynomial.coeff_X_one]

abbrev A (_ : ℤ) : ModuleCat ℤ := Z
def cutoff (n : ℕ) : ℤ := n

theorem cutoff_monotone : Monotone cutoff := by
  intro i j hij
  dsimp only [cutoff]
  omega

theorem cutoff_cofinal (s : ℤ) : ∃ n : ℕ, s < cutoff n := by
  refine ⟨s.toNat + 1, ?_⟩
  dsimp only [cutoff]
  omega

local notation "T" => cofinalIntegerProductTailTower A cutoff cutoff_monotone
local notation "HT" => cofinalIntegerProductTailTower (fun s => H.obj (A s))
  cutoff cutoff_monotone
local notation "πT" n => Pi.π (fun n : ℕ => T.obj (op n)) n
local notation "πHT" n => Pi.π (fun n : ℕ => HT.obj (op n)) n
local notation "μT" => integerProductTailCoordinate A 0 0
local notation "μHT" => integerProductTailCoordinate (fun s => H.obj (A s)) 0 0
local notation "β" => cofinalIntegerProductTailProductComparison H A cutoff cutoff_monotone

/-- The original native unit row in each chosen tail. -/
def tailUnitRow (n : ℕ) : Z ⟶ T.obj (op n) := Pi.lift (fun _ => 𝟙 Z)

def tailUnit : Z ⟶ sequentialProduct T := Pi.lift tailUnitRow
def tailPoint : sequentialProduct T := tailUnit (1 : ℤ)

/-- The native original zero-cutoff coordinate reads the integral unit. -/
theorem tailUnit_coordinate_zero : tailUnit ≫ πT 0 ≫ μT = 𝟙 Z := by
  rw [integerProductTailCoordinate_nat A 0 0, ← Category.assoc, tailUnit, Pi.lift_comp_π,
    tailUnitRow, Pi.lift_comp_π]

theorem tailPoint_coordinate_zero : (πT 0 ≫ μT) tailPoint = 1 := by
  exact congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) tailUnit_coordinate_zero

/-- The original double-product comparison followed by its actual zero-cutoff reader. -/
def tailReader : H.obj (sequentialProduct T) ⟶ G := β ≫ πHT 0 ≫ μHT ≫ (ρ_ G).hom

theorem tailReader_tmul (p : Poly) (y : sequentialProduct T) :
    tailReader (p ⊗ₜ[ℤ] y) = ((πT 0 ≫ μT) y) • p := by
  have h : β ≫ πHT 0 ≫ μHT = H.map (πT 0 ≫ μT) :=
    cofinalIntegerProductTailProductComparison_coordinate H A cutoff cutoff_monotone 0 0
  change (ρ_ G).hom ((β ≫ πHT 0 ≫ μHT) (p ⊗ₜ[ℤ] y)) = _
  rw [h]
  change (ρ_ G).hom ((G ◁ (πT 0 ≫ μT)) (p ⊗ₜ[ℤ] y)) = _
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply]

/-- This is a nonzero coordinate of the actual cofinal double-product comparison. -/
theorem tailReader_X : tailReader (Polynomial.X ⊗ₜ[ℤ] tailPoint) = Polynomial.X := by
  rw [tailReader_tmul, tailPoint_coordinate_zero, one_smul]

theorem tailReader_X_coefficient_one :
    (tailReader (Polynomial.X ⊗ₜ[ℤ] tailPoint)).coeff 1 = 1 := by
  rw [tailReader_X, Polynomial.coeff_X_one]

def scalarTwo : Z ⟶ Z :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

theorem scalarTwo_one : scalarTwo (1 : ℤ) = 2 := by norm_num [scalarTwo]

theorem scalarTwo_ne_id : scalarTwo ≠ 𝟙 Z := by
  intro h
  have hx := scalarTwo_one
  rw [h] at hx
  norm_num at hx

def tailCoefficient : T ⟶ T :=
  cofinalIntegerProductTailCoefficientMap cutoff cutoff_monotone (fun _ => scalarTwo)

def mappedTailCoefficient : HT ⟶ HT :=
  cofinalIntegerProductTailCoefficientMap cutoff cutoff_monotone (fun _ => H.map scalarTwo)

/-- The actual scalar-two comparison square is earned from the full coefficient law. -/
theorem tail_scalar_two_square :
    H.map (sequentialProductMap tailCoefficient) ≫ β =
      β ≫ sequentialProductMap mappedTailCoefficient :=
  cofinalIntegerProductTailProductComparison_coefficient H cutoff cutoff_monotone
    (fun _ => scalarTwo)

theorem tailCoefficient_coordinate_zero :
    sequentialProductMap tailCoefficient ≫ πT 0 ≫ μT = πT 0 ≫ μT ≫ scalarTwo := by
  rw [← Category.assoc, sequentialProductMap_π, Category.assoc]
  change πT 0 ≫ integerProductTailCoefficientMap (fun _ => scalarTwo) 0 ≫ μT = _
  rw [integerProductTailCoefficientMap_coordinate]

def tailTwoReader : H.obj (sequentialProduct T) ⟶ G :=
  H.map (sequentialProductMap tailCoefficient) ≫ tailReader

theorem tailTwoReader_tmul (p : Poly) (y : sequentialProduct T) :
    tailTwoReader (p ⊗ₜ[ℤ] y) = scalarTwo ((πT 0 ≫ μT) y) • p := by
  change tailReader ((G ◁ sequentialProductMap tailCoefficient) (p ⊗ₜ[ℤ] y)) = _
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, tailReader_tmul]
  change ((sequentialProductMap tailCoefficient ≫ πT 0 ≫ μT) y) • p = _
  rw [tailCoefficient_coordinate_zero]

/-- The original nonidentity coefficient computes twice the nonzero polynomial coordinate. -/
theorem tailTwoReader_X :
    tailTwoReader (Polynomial.X ⊗ₜ[ℤ] tailPoint) = (2 : ℤ) • Polynomial.X := by
  rw [tailTwoReader_tmul, tailPoint_coordinate_zero, scalarTwo_one]

theorem tailTwoReader_X_coefficient_one :
    (tailTwoReader (Polynomial.X ⊗ₜ[ℤ] tailPoint)).coeff 1 = 2 := by
  rw [tailTwoReader_X, AddMonoidAlgebra.coeff_smul_apply]
  norm_num

end PolynomialTensorProductTailComparisonTests
