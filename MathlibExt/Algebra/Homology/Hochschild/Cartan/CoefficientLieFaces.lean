/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientConnection
public import MathlibExt.Algebra.Homology.Hochschild.Cartan.ContractionHomology

/-!
# Coefficient Lie operators commute with the native Hochschild faces

The endpoint equations are the connection's module Leibniz rule.
For interior faces, the existing regular Lie/face law on a word
with coefficient 1 gives the required tail equation. Applying the
actual coefficient map a↦a·m transports that equation to M.

Every face remains a face of the existing nonunital coefficient
complex. Their signed sum is the original symmetric boundary.
No cyclic rotation or Connes operator on arbitrary M is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

local notation "K" => Symmetric.chainComplex k A M

/-- The ordinary native coefficient face on the existing symmetric tensor object. -/
abbrev face (n : ℕ) (i : Fin (n + 2)) : K.X (n + 1) ⟶ K.X n :=
  NonUnital.face (CoefficientExtension.leftBase k A M) (CoefficientExtension.rightBase k A M)
    (CoefficientExtension.ordinary_actions_commute k A M) n i

theorem face_first_tprod (n : ℕ) (m : M) (a : Fin (n + 1) → A) :
    (face k A M n 0).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      a 0 • m ⊗ₜ[k] PiTensorProduct.tprod k (hochschildDropFirst a) := by
  simpa only [face] using NonUnital.face_first_tprod
    (CoefficientExtension.leftBase k A M) (CoefficientExtension.rightBase k A M)
    (CoefficientExtension.ordinary_actions_commute k A M) n m a

theorem face_inner_tprod (n : ℕ) (i : Fin n) (m : M) (a : Fin (n + 1) → A) :
    (face k A M n i.castSucc.succ).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      m ⊗ₜ[k] PiTensorProduct.tprod k (hochschildMulAdjacent i a) :=
  NonUnital.face_inner_tprod _ _ _ n i m a

theorem face_last_tprod (n : ℕ) (m : M) (a : Fin (n + 1) → A) :
    (face k A M n (Fin.last (n + 1))).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      a (Fin.last n) • m ⊗ₜ[k] PiTensorProduct.tprod k (hochschildDropLast a) :=
  NonUnital.face_last_tprod _ _ _ n m a

/-- The signed sum is the actual native symmetric coefficient boundary. -/
theorem boundary_faces (n : ℕ) : K.d (n + 1) n =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • face k A M n i := by
  rw [← CoefficientExtension.base_boundary k A M n]
  simpa only [CoefficientExtension.baseComplex, face] using NonUnital.complex_d
    (l := CoefficientExtension.leftBase k A M) (r := CoefficientExtension.rightBase k A M)
    (h := CoefficientExtension.ordinary_actions_commute k A M) n

/-- Removing an integer sign from the published regular weighted-face law requires no division. -/
theorem regular_unweighted (D : Derivation k A A) (n : ℕ) (i : Fin (n + 2)) :
    lieDerivative k A D (n + 1) ≫ NonUnital.regularFace k A n i =
      NonUnital.regularFace k A n i ≫ lieDerivative k A D n := by
  let s : ℤ := (-1 : ℤ) ^ i.val
  have hs : s * s = 1 := by
    dsimp [s]
    rw [← pow_add, show i.val + i.val = 2 * i.val from by omega, pow_mul]
    norm_num
  have h := congrArg (fun f => s • f) (lieDerivative_weightedFace k A D n i)
  simpa only [comp_zsmul, zsmul_comp, smul_smul, hs, one_smul] using h

/-- The actual coefficient map transports a regular head to its action on a fixed m. -/
def headFromRegular (m : M) : A →ₗ[k] M where
  toFun a := a • m
  map_add' a b := add_smul a b m
  map_smul' r a := smul_assoc r a m

@[simp]
theorem headFromRegular_apply (m : M) (a : A) : headFromRegular k A M m a = a • m := rfl

theorem dropFirst_update_zero (n : ℕ) (a : Fin (n + 1) → A) (b : A) :
    hochschildDropFirst (Function.update a 0 b) = hochschildDropFirst a := by
  funext i
  simp [hochschildDropFirst]

theorem dropFirst_update_succ (n : ℕ) (a : Fin (n + 1) → A) (i : Fin n) (b : A) :
    hochschildDropFirst (Function.update a i.succ b) =
      Function.update (hochschildDropFirst a) i b := by
  funext j
  by_cases hj : j = i <;> simp [hochschildDropFirst, hj]

theorem dropLast_update_castSucc (n : ℕ) (a : Fin (n + 1) → A) (i : Fin n) (b : A) :
    hochschildDropLast (Function.update a i.castSucc b) =
      Function.update (hochschildDropLast a) i b := by
  funext j
  by_cases hj : j = i <;> simp [hochschildDropLast, hj]

theorem dropLast_update_last (n : ℕ) (a : Fin (n + 1) → A) (b : A) :
    hochschildDropLast (Function.update a (Fin.last n) b) = hochschildDropLast a := by
  funext i
  simp [hochschildDropLast]

/-- The coefficient connection earns commutation with the native first action face. -/
@[reassoc]
theorem first (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    coefficientLie k A M D c (n + 1) ≫ face k A M n 0 =
      face k A M n 0 ≫ coefficientLie k A M D c n := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, coefficientLie_tprod, map_add, map_sum,
    face_first_tprod, Fin.sum_univ_succ, dropFirst_update_zero, dropFirst_update_succ,
    Function.update_same]
  have hzero (i : Fin n) : Function.update a i.succ (D (a i.succ)) 0 = a 0 := by simp
  simp only [hzero]
  rw [c.leibniz]
  simp only [TensorProduct.add_tmul]
  abel

/-- The same module Leibniz rule earns commutation with the actual last action face. -/
@[reassoc]
theorem last (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    coefficientLie k A M D c (n + 1) ≫ face k A M n (Fin.last (n + 1)) =
      face k A M n (Fin.last (n + 1)) ≫ coefficientLie k A M D c n := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, coefficientLie_tprod, map_add, map_sum,
    face_last_tprod, Fin.sum_univ_castSucc, dropLast_update_castSucc, dropLast_update_last,
    Function.update_same]
  have hlast (i : Fin n) : Function.update a i.castSucc (D (a i.castSucc)) (Fin.last n) =
      a (Fin.last n) := by simp
  simp only [hlast]
  rw [c.leibniz]
  simp only [TensorProduct.add_tmul]
  abel

/-- The published regular interior-face equation transports to every coefficient module via a↦a·m. -/
@[reassoc]
theorem inner (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) (i : Fin n) :
    coefficientLie k A M D c (n + 1) ≫ face k A M n i.castSucc.succ =
      face k A M n i.castSucc.succ ≫ coefficientLie k A M D c n := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  have hreg := ConcreteCategory.congr_hom (regular_unweighted k A D n i.castSucc.succ)
    (word k A (n + 1) 1 a)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, lieDerivative_tprod, map_add, map_sum,
    NonUnital.regularFace_inner_tprod, D.map_one_eq_zero, TensorProduct.zero_tmul, map_zero,
    zero_add] at hreg
  have h := congrArg (TensorProduct.map (headFromRegular k A M m) LinearMap.id) hreg
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, headFromRegular_apply,
    one_smul] at h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, coefficientLie_tprod, map_add, map_sum,
    face_inner_tprod]
  exact congrArg (fun x => c.map m ⊗ₜ[k] PiTensorProduct.tprod k (hochschildMulAdjacent i a) + x) h

/-- Every actual native coefficient face commutes with the coefficient Lie operator. -/
@[reassoc]
theorem all_faces (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (n : ℕ) (i : Fin (n + 2)) :
    coefficientLie k A M D c (n + 1) ≫ face k A M n i =
      face k A M n i ≫ coefficientLie k A M D c n := by
  refine Fin.cases (first k A M D c n) (fun j => ?_) i
  refine Fin.lastCases ?_ (fun l => inner k A M D c n l) j
  simpa only [Fin.succ_last] using last k A M D c n

/-- Summing the earned face equations gives compatibility with the actual signed Hochschild boundary. -/
@[reassoc]
theorem boundary (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    coefficientLie k A M D c (n + 1) ≫ K.d (n + 1) n =
      K.d (n + 1) n ≫ coefficientLie k A M D c n := by
  rw [boundary_faces]
  simp only [comp_sum, sum_comp, comp_zsmul, zsmul_comp, all_faces]

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie
