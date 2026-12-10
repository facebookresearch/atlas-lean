/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.ConnesBoundary
public import MathlibExt.Algebra.Homology.Hochschild.AdjacentBarResolution
public import MathlibExt.Algebra.Homology.Hochschild.EnvelopingCoefficient
public import MathlibExt.Algebra.Homology.Hochschild.AntisymmetricBarWords
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.PiTensorProduct
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Noncommutative Connes and enveloping-bar coordinates

The off-diagonal units in Mat₂(ℤ/6) are distinct non-unit inputs. The tests
compute the cyclic norm and insertion before the degree-one Connes boundary,
then read each of its four signed terms by independently constructed tensor
coordinates. The same inputs test the multiplication augmentation and the
right enveloping action; reversing its two outer factors changes a nonzero
matrix unit to zero. A commutative product algebra separately tests a nonzero
antisymmetric unit-outer word and its outer-difference coordinate.
-/

@[expose] public section
noncomputable section

open CategoryTheory ModuleCat.Algebra.Hochschild
open scoped TensorProduct

namespace MathlibExtTest.ConnesEnvelopingBar

private abbrev k := ZMod 6
private abbrev A := Matrix (Fin 2) (Fin 2) k
private def x : A := !![0, 1; 0, 0]
private def y : A := !![0, 0; 1, 0]
private def e00 : A := !![1, 0; 0, 0]
private def e11 : A := !![0, 0; 0, 1]

private def pair (a b : A) : A ⊗[k] TensorPower k 1 A :=
  a ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => b)

private def triple (a b c : A) : A ⊗[k] TensorPower k 2 A :=
  a ⊗ₜ[k] PiTensorProduct.tprod k (Fin.cons b (fun _ : Fin 1 => c))

private def entry (i j : Fin 2) : A →ₗ[k] k where
  toFun a := a i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Read three chosen coefficient coordinates through the native tensor universal property. -/
private def tripleRead {M : Type} [AddCommGroup M] [Module k M]
    (f₀ f₁ f₂ : M →ₗ[k] k) : M ⊗[k] TensorPower k 2 M →ₗ[k] k :=
  TensorProduct.lift (f₀.smulRight
    (PiTensorProduct.lift
      ((MultilinearMap.mkPiRing k (Fin 2) (1 : k)).compLinearMap
        (Fin.cons f₁ (fun _ : Fin 1 => f₂)))))

private theorem tripleRead_tprod {M : Type} [AddCommGroup M] [Module k M]
    (f₀ f₁ f₂ : M →ₗ[k] k) (a : M) (s : Fin 2 → M) :
    tripleRead f₀ f₁ f₂ (a ⊗ₜ[k] PiTensorProduct.tprod k s) =
      f₀ a * f₁ (s 0) * f₂ (s 1) := by
  simp [tripleRead, MultilinearMap.mkPiRing_apply, Fin.prod_univ_two,
    smul_eq_mul, mul_assoc]

private theorem tripleRead_triple (f₀ f₁ f₂ : A →ₗ[k] k) (a b c : A) :
    tripleRead f₀ f₁ f₂ (triple a b c) = f₀ a * f₁ b * f₂ c := by
  simp only [triple, tripleRead_tprod, Fin.cons_zero]
  rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_succ]

private theorem rotate_pair (a b : A) :
    TensorPower.consCyclicOperator k A 1 (pair a b) = -(pair b a) := by
  let v : Fin 2 → A := Fin.cons a (fun _ : Fin 1 => b)
  have hi : (fun i : Fin 1 => v i.castSucc) = (fun _ : Fin 1 => a) := by
    funext i
    have h : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have h := TensorPower.consCyclicOperator_tmul k A 1 v
  change TensorPower.consCyclicOperator k A 1 (pair a b) =
    (-1 : k) ^ 1 • (b ⊗ₜ[k] PiTensorProduct.tprod k
      (fun i : Fin 1 => v i.castSucc)) at h
  rw [hi] at h
  simpa only [pow_one, neg_smul, one_smul, TensorProduct.neg_tmul, pair] using h

private theorem rotate_triple (a b c : A) :
    TensorPower.consCyclicOperator k A 2 (triple a b c) = triple c a b := by
  let v : Fin 3 → A := Fin.cons a (Fin.cons b (fun _ : Fin 1 => c))
  have hi : (fun i : Fin 2 => v i.castSucc) = Fin.cons a (fun _ : Fin 1 => b) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have h : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
  have h := TensorPower.consCyclicOperator_tmul k A 2 v
  change TensorPower.consCyclicOperator k A 2 (triple a b c) =
    (-1 : k) ^ 2 • (c ⊗ₜ[k] PiTensorProduct.tprod k
      (fun i : Fin 2 => v i.castSucc)) at h
  rw [hi] at h
  simpa only [pow_two, neg_mul_neg, one_mul, one_smul, triple] using h

private theorem norm_pair (a b : A) :
    TensorPower.consNorm k A 1 (pair a b) = pair a b - pair b a := by
  have hN : TensorPower.consNorm k A 1 =
      1 + TensorPower.consCyclicOperator k A 1 := by
    simp only [TensorPower.consNorm_eq_sum, Finset.sum_range_succ,
      Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  rw [hN]
  change pair a b + TensorPower.consCyclicOperator k A 1 (pair a b) = _
  rw [rotate_pair]
  rfl

/-- Compute from N, insertion and signed rotation, without the public B₁ value lemma. -/
private theorem boundaryWith_pair (e a b : A) :
    (NonUnital.connesBoundaryWith k A e 1).hom (pair a b) =
      triple e a b - triple e b a + triple a e b - triple b e a := by
  change TensorPower.consInsert k A e 1
      (TensorPower.consNorm k A 1 (pair a b)) -
    TensorPower.consCyclicOperator k A 2
      (TensorPower.consInsert k A e 1
        (TensorPower.consNorm k A 1 (pair a b))) = _
  rw [norm_pair]
  simp only [map_sub, pair, TensorPower.consInsert_tmul]
  change (triple e a b - triple e b a) -
    (TensorPower.consCyclicOperator k A 2 (triple e a b) -
      TensorPower.consCyclicOperator k A 2 (triple e b a)) = _
  rw [rotate_triple, rotate_triple]
  abel

private theorem boundary_pair (a b : A) :
    (NonUnital.connesBoundary k A 1).hom (pair a b) =
      triple 1 a b - triple 1 b a + triple a 1 b - triple b 1 a :=
  boundaryWith_pair 1 a b

private theorem boundaryRead_pair (f₀ f₁ f₂ : A →ₗ[k] k) (a b : A) :
    tripleRead f₀ f₁ f₂ ((NonUnital.connesBoundary k A 1).hom (pair a b)) =
      f₀ 1 * f₁ a * f₂ b - f₀ 1 * f₁ b * f₂ a +
        f₀ a * f₁ 1 * f₂ b - f₀ b * f₁ 1 * f₂ a := by
  erw [boundary_pair]
  simp only [map_add, map_sub, tripleRead_triple]

-- The two inputs are non-units; their product order is visible.
example : x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y := by decide

private theorem xy : x * y = e00 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [x, y, e00, Matrix.mul_apply, Fin.sum_univ_two]

private theorem yx : y * x = e11 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [x, y, e11, Matrix.mul_apply, Fin.sum_univ_two]

example : x * y ≠ y * x := by rw [xy, yx]; decide

-- B₁ has four ordered tensors, including both negative terms.
example : (NonUnital.connesBoundary k A 1).hom (pair x y) =
    triple 1 x y - triple 1 y x + triple x 1 y - triple y 1 x :=
  boundary_pair x y

example :
    tripleRead (entry 0 0) (entry 0 1) (entry 1 0)
      ((NonUnital.connesBoundary k A 1).hom (pair x y)) = 1 ∧
    tripleRead (entry 0 0) (entry 1 0) (entry 0 1)
      ((NonUnital.connesBoundary k A 1).hom (pair x y)) = -1 ∧
    tripleRead (entry 0 1) (entry 0 0) (entry 1 0)
      ((NonUnital.connesBoundary k A 1).hom (pair x y)) = 1 ∧
    tripleRead (entry 1 0) (entry 0 0) (entry 0 1)
      ((NonUnital.connesBoundary k A 1).hom (pair x y)) = -1 := by
  simp only [boundaryRead_pair]
  decide

example : (NonUnital.connesBoundary k A 1).hom (pair x y) ≠ 0 := by
  intro h
  have hv := congrArg (tripleRead (entry 0 0) (entry 0 1) (entry 1 0)) h
  have : (1 : k) = 0 := by
    erw [boundaryRead_pair] at hv
    simp only [map_zero] at hv
    convert hv using 1 <;> decide
  exact (by decide : (1 : k) ≠ 0) this

example : (NonUnital.connesBoundary k A 1).hom (pair x y) ≠
    triple 1 x y + triple 1 y x + triple x 1 y + triple y 1 x := by
  intro h
  have hv := congrArg (tripleRead (entry 0 0) (entry 1 0) (entry 0 1)) h
  have : (-1 : k) = 1 := by
    erw [boundaryRead_pair] at hv
    simp only [map_add, tripleRead_triple] at hv
    convert hv using 1 <;> decide
  exact (by decide : (-1 : k) ≠ 1) this

-- The arbitrary-element operator and the actual homotopy use the same tested coordinates.
example : (NonUnital.connesBoundaryWith k A e00 1).hom (pair x y) =
    triple e00 x y - triple e00 y x + triple x e00 y - triple y e00 x :=
  boundaryWith_pair e00 x y

example : tripleRead (entry 0 0) (entry 0 1) (entry 1 0)
    (((NonUnital.connesBoundaryHomotopy k A).hom 1 2).hom (pair x y)) = 1 := by
  rw [NonUnital.connesBoundaryHomotopy_hom]
  erw [boundaryRead_pair]
  decide

-- Finite matrix freeness supplies the project's actual ground-projectivity input.
private instance : Module.Projective k A := by infer_instance

private abbrev resolution := AdjacentBar.envelopingBarProjectiveResolution k A

private theorem augmentation_pair (a b : A) :
    ((resolution.π.f 0).hom (pair a b)).down = a * b := by
  rw [AdjacentBar.envelopingBarProjectiveResolution_π,
    AdjacentBar.envelopingBarAugmentationMap_f_zero]
  erw [AdjacentBar.envelopingBarAugmentation_apply]
  exact AdjacentBar.underlyingBarAugmentationLinear_tprod k A a (fun _ : Fin 1 => b)

example : ((resolution.π.f 0).hom (pair x y)).down = e00 := by
  rw [augmentation_pair, xy]

example : ((resolution.π.f 0).hom (pair y x)).down = e11 := by
  rw [augmentation_pair, yx]

example : ((resolution.π.f 0).hom (pair x y)).down ≠
    ((resolution.π.f 0).hom (pair y x)).down := by
  rw [augmentation_pair, augmentation_pair, xy, yx]
  decide

-- This right E-action is bma, not amb.
private def rightActionValue : A :=
  letI := EnvelopingCoefficient.rightEnvelopingModule k A A
  MulOpposite.op (x ⊗ₜ[k] MulOpposite.op y) • e00

private theorem rightActionValue_eq : rightActionValue = e11 := by
  letI := EnvelopingCoefficient.rightEnvelopingModule k A A
  change MulOpposite.op (x ⊗ₜ[k] MulOpposite.op y) • e00 = e11
  rw [EnvelopingCoefficient.rightEnvelopingModule_tmul]
  change (y * e00) * x = e11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [x, y, e00, e11, Matrix.mul_apply, Fin.sum_univ_two]

example : rightActionValue = e11 ∧ rightActionValue ≠ 0 := by
  rw [rightActionValue_eq]
  exact ⟨rfl, by decide⟩

example : rightActionValue ≠ (x * e00) * y := by
  rw [rightActionValue_eq]
  have h : (x * e00) * y = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x, y, e00, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h]
  decide

-- The commutative product algebra has a nonzero unit-outer word and outer difference.
private abbrev C := k × k
private def u : C := (1, 0)
private def fstLinear : C →ₗ[k] k where
  toFun a := a.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private def opSndLinear : Cᵐᵒᵖ →ₗ[k] k where
  toFun a := a.unop.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private def outerRead : AdjacentBar.EnvelopingAlgebra k C →ₗ[k] k :=
  TensorProduct.lift (fstLinear.smulRight opSndLinear)

private theorem antisymmetric_one :
    AdjacentBar.antisymmetricBarWord k C 1 (fun _ : Fin 1 => u) =
      AdjacentBar.unitOuterWord k C 1 (fun _ : Fin 1 => u) := by
  simp [AdjacentBar.antisymmetricBarWord]

example : tripleRead fstLinear fstLinear fstLinear
    (AdjacentBar.antisymmetricBarWord k C 1 (fun _ : Fin 1 => u)) = 1 := by
  rw [antisymmetric_one]
  simp [AdjacentBar.unitOuterWord, tripleRead_tprod, fstLinear, u]
  change ((Fin.snoc (fun _ : Fin 1 => u) (1 : C)) (Fin.last 1)).1 = 1
  simp only [Fin.snoc_last]

example : outerRead (AdjacentBar.outerDifference k C u) = 1 ∧
    AdjacentBar.outerDifference k C u ≠ 0 := by
  have hv : outerRead (AdjacentBar.outerDifference k C u) = 1 := by
    simp [outerRead, AdjacentBar.outerDifference, fstLinear, opSndLinear, u, smul_eq_mul]
  refine ⟨hv, ?_⟩
  intro h
  have hh := congrArg outerRead h
  rw [hv, map_zero] at hh
  exact (by decide : (1 : k) ≠ 0) hh

end MathlibExtTest.ConnesEnvelopingBar
