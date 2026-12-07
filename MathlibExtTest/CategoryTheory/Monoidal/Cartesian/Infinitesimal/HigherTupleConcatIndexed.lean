/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleConcatIndexed
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DualNumber

/-!
# Three higher tuple blocks with unequal orders

The orders are `1`, `2`, and `1`. The outer blocks are independent square-zero
coordinates, and the middle block is the root of `X³`. The native order-four
concatenation retains all three inputs, including the mixed product `x y² z`,
whose highest mixed coefficient is `1`. This rules out order three.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj DualNumber

namespace HigherTupleConcatIndexedTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Xq : Polynomial ℚ := Polynomial.X
private abbrev K := AdjoinRoot (Xq ^ 3)
private abbrev A := DualNumber K
private abbrev R := DualNumber A
private abbrev T := 𝟙_ Type
private abbrev D (order arity : ℕ) := higherInfinitesimalsTuple R order arity

private def t : K := AdjoinRoot.root (Xq ^ 3)
private def inner : A := TrivSqZeroExt.inr 1
private def x : R := TrivSqZeroExt.inl inner
private def embed : K →+* R := (TrivSqZeroExt.inlHom A A).comp (TrivSqZeroExt.inlHom K K)
private def y : R := embed t
private def z : R := TrivSqZeroExt.inr 1

private theorem t_cube : t ^ 3 = 0 := by
  change (AdjoinRoot.mk (Xq ^ 3) Xq) ^ 3 = 0
  rw [← map_pow, AdjoinRoot.mk_self]

private theorem x_sq : x ^ 2 = 0 := by
  have hz : inner * inner = 0 := TrivSqZeroExt.inr_mul_inr K _ _
  calc
    x ^ 2 = (TrivSqZeroExt.inl (inner * inner) : R) :=
      (pow_two x).trans (TrivSqZeroExt.inl_mul_inl A inner inner)
    _ = 0 := by rw [hz, TrivSqZeroExt.inl_zero]

private theorem y_cube : y ^ 3 = 0 := by
  rw [y, ← map_pow, t_cube, map_zero]

private theorem z_sq : z ^ 2 = 0 := (pow_two z).trans (TrivSqZeroExt.inr_mul_inr A _ _)

private def coeff₂ : K →ₗ[ℚ] ℚ :=
  (Polynomial.lcoeff ℚ 2).comp (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow 3))

private theorem coeff₂_t_sq : coeff₂ (t ^ 2) = 1 := by
  rw [t, AdjoinRoot.root, ← map_pow]
  change (AdjoinRoot.modByMonicHom _ (AdjoinRoot.mk (Xq ^ 3) (Xq ^ 2))).coeff 2 = 1
  rw [AdjoinRoot.modByMonicHom_mk,
    (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow 3)).2 (by simp; decide)]
  simp

private def marker (a : R) : ℚ := coeff₂ a.snd.snd

private theorem mixed_marker : marker ((x * y ^ 2) * z) = 1 := by
  have hy : y ^ 2 = (TrivSqZeroExt.inl (TrivSqZeroExt.inl (t ^ 2) : A) : R) :=
    (map_pow embed t 2).symm
  have hinner : inner * (TrivSqZeroExt.inl (t ^ 2) : A) = TrivSqZeroExt.inr (t ^ 2) := by
    change (TrivSqZeroExt.inr (1 : K) : A) * _ = _
    rw [mul_comm, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  have hxy : x * y ^ 2 = (TrivSqZeroExt.inl (TrivSqZeroExt.inr (t ^ 2) : A) : R) := by
    rw [hy]
    exact (TrivSqZeroExt.inl_mul_inl A inner (TrivSqZeroExt.inl (t ^ 2))).trans
      (congrArg (fun a : A ↦ (TrivSqZeroExt.inl a : R)) hinner)
  have hz : (TrivSqZeroExt.inl (TrivSqZeroExt.inr (t ^ 2) : A) : R) * z =
      TrivSqZeroExt.inr ((TrivSqZeroExt.inr (t ^ 2) : A) • (1 : A)) :=
    TrivSqZeroExt.inl_mul_inr (TrivSqZeroExt.inr (t ^ 2) : A) (1 : A)
  rw [hxy, hz, smul_eq_mul, mul_one]
  exact coeff₂_t_sq

private def point (order : ℕ) (a : R) (ha : a ^ (order + 1) = 0) : T ⟶ D order 1 :=
  higherInfinitesimalsTuple.lift R order 1 (fun _ ↦ ↾fun _ ↦ a) (by
    intro _
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply ConcreteCategory.hom_ext
    intro s
    let ev : (T ⟶ R) →+* R :=
      { toFun := fun f ↦ f s
        map_one' := rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact (map_pow ev (↾fun _ : T ↦ a) _).trans ha)

private def orders : Fin 3 → ℕ := ![1, 2, 1]
private abbrev Blocks := fun b : Fin 3 ↦ D (orders b) 1

private def inputs : ∀ b : Fin 3, T ⟶ Blocks b
  | ⟨0, _⟩ => point 1 x x_sq
  | ⟨1, _⟩ => point 2 y y_cube
  | ⟨2, _⟩ => point 1 z z_sq
  | ⟨n + 3, h⟩ => False.elim (by omega)

private def labels : (Σ _ : Fin 3, Fin 1) ≃ Fin 3 where
  toFun := Sigma.fst
  invFun i := ⟨i, 0⟩
  left_inv := by rintro ⟨i, j⟩; exact congrArg (Sigma.mk i) (Subsingleton.elim 0 j)
  right_inv _ := rfl

private def tuple : T ⟶ D (∑ b, orders b) 3 :=
  Pi.lift inputs ≫ concatIndexed R orders (fun _ ↦ 1) labels

private def read {order : ℕ} (q : T ⟶ D order 3) (j : Fin 3) : R :=
  (q ≫ coord R order 3 j) PUnit.unit

private theorem projection (i : Fin 3) :
    read tuple i = (inputs i ≫ coord R (orders i) 1 0) PUnit.unit := by
  unfold read tuple concatIndexed
  rw [Category.assoc, lift_coord]
  change (Pi.lift inputs ≫ Pi.π Blocks i ≫ coord R (orders i) 1 0) PUnit.unit = _
  rw [Pi.lift_comp_π_assoc]

private theorem point_read (order : ℕ) (a : R) (ha : a ^ (order + 1) = 0) :
    (point order a ha ≫ coord R order 1 0) PUnit.unit = a := by
  unfold point
  rw [lift_coord]
  rfl

private theorem read₀ : read tuple 0 = x := (projection 0).trans (point_read 1 x x_sq)

private theorem read₁ : read tuple 1 = y := (projection 1).trans (point_read 2 y y_cube)

private theorem read₂ : read tuple 2 = z := (projection 2).trans (point_read 1 z z_sq)

example : read tuple 0 = x ∧ read tuple 1 = y ∧ read tuple 2 = z := ⟨read₀, read₁, read₂⟩

example : marker ((read tuple 0 * read tuple 1 ^ 2) * read tuple 2) = 1 := by
  rw [read₀, read₁, read₂, mixed_marker]

example : ¬ ∃ q : T ⟶ D 3 3, ∀ j, read q j = read tuple j := by
  rintro ⟨q, hq⟩
  let word : Fin 4 → Fin 3 := ![0, 1, 1, 2]
  have hz := prod_coord R 3 3 q word
  rw [Fin.prod_univ_succ, Fin.prod_univ_three] at hz
  have he : read q 0 * (read q 1 * read q 1 * read q 2) = 0 :=
    ConcreteCategory.congr_hom hz PUnit.unit
  simp only [hq, read₀, read₁, read₂] at he
  rw [← pow_two, ← mul_assoc] at he
  have hm : marker 0 = 0 := map_zero coeff₂
  exact one_ne_zero (mixed_marker.symm.trans ((congrArg marker he).trans hm))

example : (∑ b, orders b) = 4 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_two]
  rfl

example : (∏ᶜ fun _ : Fin 0 ↦ D 0 0) ⟶ D (∑ _ : Fin 0, (0 : ℕ)) 0 :=
  concatIndexed R (fun _ : Fin 0 ↦ 0) (fun _ ↦ 0) (Equiv.equivOfIsEmpty _ _)

end HigherTupleConcatIndexedTest
