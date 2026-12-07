/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.Operators

/-!
# The connective Cartan b/B identities with their normalization

The canonical raw Connes operator has unit-tail summands. In degree
one, eB+Be+Eb+bE equals the Lie derivative plus D(a_0)a_1 ⊗ 1.
The extra term vanishes under the actual normalization projection.
Degree zero already satisfies eB=L. The first contraction/boundary
and upward-homotopy/B equations use the same canonical operators.

This module proves the degree-zero and degree-one Cartan window.
It does not replace the higher-degree E cancellation by an input field.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- The native raw boundary is zero in degree one for a commutative coefficient algebra. -/
theorem regular_boundary_one_zero : (NonUnital.bComplex k A).d 1 0 = 0 := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  rw [NonUnital.bComplex_d]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Fin.sum_univ_two]
  simp [NonUnital.regularFace_first_tprod, NonUnital.regularFace_last_tprod,
    hochschildDropFirst, hochschildDropLast, mul_comm]

/-- The first contraction annihilates the actual degree-two Hochschild boundary. -/
@[reassoc]
theorem contraction_boundary_two (D : Derivation k A A) :
    (NonUnital.bComplex k A).d 2 1 ≫ contraction k A D 0 = 0 := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  have ha : a = Fin.cons (a 0) (fun _ : Fin 1 => a 1) := by
    funext i
    fin_cases i <;> rfl
  rw [ha]
  change (contraction k A D 0).hom
    (((NonUnital.bComplex k A).d 2 1).hom (wordTwo k A m (a 0) (a 1))) = 0
  rw [boundary_two_word, map_add, map_sub, contraction_zero_tprod,
    contraction_zero_tprod, contraction_zero_tprod]
  have h : D (a 1) * (m * a 0) - D (a 0 * a 1) * m + D (a 0) * (a 1 * m) = 0 := by
    rw [D.leibniz]
    simp only [smul_eq_mul]
    ring
  calc
    _ = wordZero k A (D (a 1) * (m * a 0) - D (a 0 * a 1) * m + D (a 0) * (a 1 * m)) := by
      simp only [wordZero, word, TensorProduct.add_tmul, TensorProduct.sub_tmul]
    _ = 0 := by rw [h]; simp [wordZero, word]

/-- The connective contraction/b equation includes both graded-commutator summands. -/
theorem contraction_b_connective (D : Derivation k A A) :
    (NonUnital.bComplex k A).d 2 1 ≫ contraction k A D 0 +
      contraction k A D 1 ≫ (NonUnital.bComplex k A).d 1 0 = 0 := by
  rw [contraction_boundary_two, regular_boundary_one_zero, CategoryTheory.Limits.comp_zero, add_zero]

/-- The degree-zero Cartan equation uses the actual raw Connes B, including its unit-tail term. -/
@[reassoc]
theorem cartan_zero (D : Derivation k A A) :
    NonUnital.connesBoundary k A 0 ≫ contraction k A D 0 = lieDerivative k A D 0 := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  have ha : a = fun i : Fin 0 => Fin.elim0 i := by funext i; exact Fin.elim0 i
  rw [ha]
  change (contraction k A D 0).hom
    ((NonUnital.connesBoundary k A 0).hom (wordZero k A m)) =
      (lieDerivative k A D 0).hom (wordZero k A m)
  rw [boundaryB_zero_word, map_add, contraction_zero_tprod, contraction_zero_tprod,
    lieDerivative_zero_tprod]
  simp only [D.map_one_eq_zero, mul_one, zero_mul, wordZero, word,
    TensorProduct.zero_tmul, add_zero]

/-- The raw degree-one Cartan sum retains all four graded-commutator terms. -/
def cartanOne (D : Derivation k A A) :
    NonUnital.chainLevel k A A 1 ⟶ NonUnital.chainLevel k A A 1 :=
  NonUnital.connesBoundary k A 1 ≫ contraction k A D 1 +
    contraction k A D 0 ≫ NonUnital.connesBoundary k A 0 +
    homotopyOne k A D ≫ (NonUnital.bComplex k A).d 2 1 +
    (NonUnital.bComplex k A).d 1 0 ≫ homotopyZero k A D

/-- The raw unit-tail operator is built from the native first face, unit insertion and signed rotation. -/
def unitTail : NonUnital.chainLevel k A A 1 ⟶ NonUnital.chainLevel k A A 1 :=
  -(NonUnital.regularFace k A 0 0 ≫ NonUnital.extraDegeneracy k A 0 ≫ NonUnital.cyclicMap k A 1)

/-- The raw unit-tail correction retains the product in the coefficient head. -/
@[simp]
theorem unitTail_word (a b : A) :
    (unitTail k A).hom (wordOne k A a b) = wordOne k A (a * b) 1 := by
  simp only [unitTail, ModuleCat.hom_neg, ModuleCat.hom_comp, LinearMap.neg_apply,
    LinearMap.comp_apply]
  rw [NonUnital.regularFace_first_tprod]
  simp only [hochschildDropFirst]
  rw [NonUnital.extraDegeneracyWith_tprod]
  change -(TensorPower.consCyclicOperator k A 1 (wordOne k A 1 (a * b))) = _
  rw [NonUnital.consCyclic_pair_value]
  simp only [neg_neg]

/-- The canonical raw Cartan sum has the actual unit-tail defect, rather than a false raw equality. -/
theorem cartan_one_raw_word (D : Derivation k A A) (a b : A) :
    (cartanOne k A D).hom (wordOne k A a b) =
      (lieDerivative k A D 1).hom (wordOne k A a b) + wordOne k A (D a * b) 1 := by
  simp only [cartanOne, ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.comp_apply, homotopyZero, ModuleCat.hom_zero, LinearMap.zero_apply,
    boundaryB_one_word, boundaryB_zero_word, map_add, map_sub,
    contraction_one_tprod, contraction_zero_tprod, map_neg, homotopyOne_tprod,
    boundary_two_word, lieDerivative_one_tprod, one_mul, mul_one]
  abel

/-- The raw degree-one defect is the coefficient-head derivative followed by the actual unit-tail operator. -/
theorem cartan_one_raw (D : Derivation k A A) :
    cartanOne k A D = lieDerivative k A D 1 + headDerivative k A D 1 ≫ unitTail k A := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  have ha : a = fun _ : Fin 1 => a 0 := by funext i; exact congrArg a (Subsingleton.elim i 0)
  rw [ha]
  simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
    headDerivative_tprod, unitTail_word] using cartan_one_raw_word k A D m (a 0)

/-- The normalization projection is the existing symmetric coefficient projection, with the regular head A. -/
abbrev normalization (n : ℕ) :
    NonUnital.chainLevel k A A n ⟶ (Symmetric.normalizedChainComplex k A A).X n :=
  (Symmetric.normalizationProjection k A A).f n

/-- The actual projection quotients each original tail by the scalar-unit submodule. -/
theorem normalization_word (n : ℕ) (m : A) (a : Fin n → A) :
    (normalization k A n).hom (word k A n m a) =
      m ⊗ₜ[k] PiTensorProduct.tprod k
        (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (a i)) := by
  rw [normalization, Symmetric.nativeNormalizationProjection_f,
    Symmetric.algebraNormalizationLevelMap_restrictScalars]
  simp [ModuleCat.Algebra.Hochschild.normalizationLevelMap, word]

private theorem quotient_unit :
    (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ 1 = 0 := by
  apply Submodule.Quotient.eq_zero_iff_mem.mpr
  exact Submodule.subset_span (by simp)

/-- A degree-one unit tail vanishes under the native normalization projection. -/
@[simp]
theorem normalization_one_unit (a : A) :
    (normalization k A 1).hom (wordOne k A a 1) = 0 := by
  rw [normalization_word]
  have h : PiTensorProduct.tprod k
      (fun _ : Fin 1 => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ 1) = 0 :=
    (PiTensorProduct.tprod k).map_coord_zero 0 (quotient_unit k A)
  rw [h, TensorProduct.tmul_zero]

/-- A last unit tail in degree two vanishes under the same actual projection. -/
@[simp]
theorem normalization_two_last_unit (a b : A) :
    (normalization k A 2).hom (wordTwo k A a b 1) = 0 := by
  rw [normalization_word]
  have h : PiTensorProduct.tprod k
      (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ
        (Fin.cons b (fun _ : Fin 1 => (1 : A)) i)) = 0 :=
    (PiTensorProduct.tprod k).map_coord_zero (1 : Fin 2) (quotient_unit k A)
  rw [h, TensorProduct.tmul_zero]

/-- The raw unit-tail operator is killed by the actual normalization, as a morphism. -/
@[reassoc]
theorem unitTail_normalization : unitTail k A ≫ normalization k A 1 = 0 := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  have ha : a = fun _ : Fin 1 => a 0 := by funext i; exact congrArg a (Subsingleton.elim i 0)
  rw [ha]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, unitTail_word, normalization_one_unit,
    ModuleCat.hom_zero, LinearMap.zero_apply]

/-- The degree-one Cartan identity holds after the actual normalization projection. -/
@[reassoc]
theorem cartan_one_normalized (D : Derivation k A A) :
    cartanOne k A D ≫ normalization k A 1 = lieDerivative k A D 1 ≫ normalization k A 1 := by
  rw [cartan_one_raw, add_comp, Category.assoc, unitTail_normalization,
    CategoryTheory.Limits.comp_zero, add_zero]

/-- The degree-zero upward-homotopy/B commutator vanishes after normalization. -/
@[reassoc]
theorem homotopyOne_B_zero_normalized (D : Derivation k A A) :
    NonUnital.connesBoundary k A 0 ≫ homotopyOne k A D ≫ normalization k A 2 = 0 := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  have ha : a = fun i : Fin 0 => Fin.elim0 i := by funext i; exact Fin.elim0 i
  rw [ha]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, boundaryB_zero_word, map_add,
    homotopyOne_tprod, D.map_one_eq_zero, normalization_two_last_unit,
    wordTwo, word, TensorProduct.zero_tmul, map_zero, add_zero,
    ModuleCat.hom_zero, LinearMap.zero_apply]

end ModuleCat.Algebra.Hochschild.Cartan
