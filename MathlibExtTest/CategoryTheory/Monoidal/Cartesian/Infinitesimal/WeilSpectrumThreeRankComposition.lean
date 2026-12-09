/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumTruncatedPolynomial
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.Fin.VecNotation

/-!
Two nonidentity maps of order-one truncated polynomial algebras give a contravariant
composite through the native loci of ranks three, two and one. The two Boolean inputs
are distinguished at the middle and final loci by the original generator coordinates.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace WeilSpectrumThreeRankCompositionTest

open WeilSpectrum
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A (n : ℕ) := TruncatedPolynomial ℤ 1 n
private abbrev gen (n : ℕ) := truncatedPolynomialX ℤ 1 n

private theorem gen_mul (n : ℕ) (i j : Fin n) : gen n i * gen n j = 0 := by
  have h := prod_X_mem (k := ℤ) (order := 1) ![i, j]
  rw [Fin.prod_univ_two] at h
  let pi := Ideal.Quotient.mkₐ ℤ (MvPolynomial.idealOfVars (Fin n) ℤ ^ 2)
  change pi (MvPolynomial.X i) * pi (MvPolynomial.X j) = 0
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h

private def image {m n : ℕ} (weights : Fin m → Fin n → ℤ) (i : Fin m) : A n :=
  ∑ j, (weights i j : A n) * gen n j

private theorem image_zero {m n : ℕ} (weights : Fin m → Fin n → ℤ)
    (word : Fin (1 + 1) → Fin m) : (∏ i, image weights (word i)) = 0 := by
  rw [Fin.prod_univ_two, image, image, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [mul_mul_mul_comm, gen_mul, mul_zero]

private def substitute {m n : ℕ} (weights : Fin m → Fin n → ℤ) : A m →ₐ[ℤ] A n :=
  quotientEval (order := 1) (image weights) (image_zero weights)

private theorem substitute_gen {m n : ℕ} (weights : Fin m → Fin n → ℤ) (i : Fin m) :
    substitute weights (gen m i) = image weights i := quotientEval_X _ _ _

private def firstWeights (_ : Fin 1) : Fin 2 → ℤ := ![2, -1]
private def secondWeights : Fin 2 → Fin 3 → ℤ := ![![1, 0, 1], ![0, 3, 0]]
private def f : A 1 →ₐ[ℤ] A 2 := substitute firstWeights
private def g : A 2 →ₐ[ℤ] A 3 := substitute secondWeights

private theorem f_gen : f (gen 1 0) = 2 * gen 2 0 - gen 2 1 := by
  rw [f, substitute_gen, image, Fin.sum_univ_two]
  have left : firstWeights 0 0 = 2 := rfl
  have right : firstWeights 0 1 = -1 := rfl
  have castTwo : ((2 : ℤ) : A 2) = 2 := Int.cast_ofNat 2
  have castNeg : ((-1 : ℤ) : A 2) = -(1 : A 2) := by
    exact (Int.cast_neg (1 : ℤ)).trans (congrArg Neg.neg Int.cast_one)
  rw [left, right, castTwo, castNeg]
  calc
    _ = 2 * gen 2 0 + -(gen 2 1) :=
      congrArg (fun z : A 2 ↦ 2 * gen 2 0 + z) (neg_one_mul (gen 2 1))
    _ = _ := (sub_eq_add_neg _ _).symm

private theorem g_gen_zero : g (gen 2 0) = gen 3 0 + gen 3 2 := by
  rw [g, substitute_gen, image, Fin.sum_univ_succ, Fin.sum_univ_two]
  have left : secondWeights 0 0 = 1 := rfl
  have mid : secondWeights 0 (Fin.succ (0 : Fin 2)) = 0 := rfl
  have right : secondWeights 0 (Fin.succ (1 : Fin 2)) = 1 := rfl
  rw [left, mid, right, Int.cast_one, Int.cast_zero, one_mul, zero_mul, one_mul, zero_add]
  rfl

private theorem g_gen_one : g (gen 2 1) = 3 * gen 3 1 := by
  rw [g, substitute_gen, image, Fin.sum_univ_succ, Fin.sum_univ_two]
  have left : secondWeights 1 0 = 0 := rfl
  have mid : secondWeights 1 (Fin.succ (0 : Fin 2)) = 3 := rfl
  have right : secondWeights 1 (Fin.succ (1 : Fin 2)) = 0 := rfl
  simp only [left, mid, right, Int.cast_zero, Int.cast_ofNat, zero_mul, add_zero, zero_add]
  rfl

private abbrev W := DualNumber ℤ
private abbrev D (n : ℕ) := higherInfinitesimalsTuple (C := Type) W 1 n
private abbrev coord (n : ℕ) := higherInfinitesimalsTuple.coord (C := Type) W 1 n
private abbrev scalars := Int.castRingHom (𝟙_ (Type 0) ⟶ W)
private abbrev rep (n : ℕ) := truncatedPolynomialRepresentableBy scalars 1 n

private abbrev toMiddle : D 3 ⟶ D 2 := WeilSpectrum.map (rep 3) (rep 2) g
private abbrev toEnd : D 2 ⟶ D 1 := WeilSpectrum.map (rep 2) (rep 1) f
private abbrev direct : D 3 ⟶ D 1 := WeilSpectrum.map (rep 3) (rep 1) (g.comp f)

private def entry (b : Bool) : Fin 3 → ℤ := if b then ![3, 1, -2] else ![1, 2, 4]
private def value (i : Fin 3) : Bool ⟶ W := ↾fun b ↦ TrivSqZeroExt.inr (entry b i)
private theorem words_zero (word : Fin (1 + 1) → Fin 3) : (∏ i, value (word i)) = 0 := by
  rw [Fin.prod_univ_two]
  apply ConcreteCategory.hom_ext
  intro b
  exact TrivSqZeroExt.inr_mul_inr ℤ _ _

private def input : Bool ⟶ D 3 := higherInfinitesimalsTuple.lift W 1 3 value words_zero
private abbrev middle := input ≫ toMiddle
private abbrev successive := middle ≫ toEnd
private abbrev composed := input ≫ direct

private def atPoint (b : Bool) : (Bool ⟶ W) →+* W where
  toFun z := z b
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def readAlgebra {n : ℕ} (x : Bool ⟶ D n) (b : Bool) : A n →+* W := by
  let := PolynomialLocus.scalarAlgebra W scalars Bool
  exact (atPoint b).comp ((rep n).homEquiv x : PointHom scalars (A n) Bool).toRingHom

private theorem read_gen {n : ℕ} (x : Bool ⟶ D n) (b : Bool) (i : Fin n) :
    readAlgebra x b (gen n i) = (x ≫ coord n i) b := by
  let := PolynomialLocus.scalarAlgebra W scalars Bool
  change ((rep n).homEquiv x : PointHom scalars (A n) Bool) (gen n i) b = _
  rw [truncatedPolynomial_homEquiv_X]

private theorem read_map {m n : ℕ} (u : A m →ₐ[ℤ] A n) (x : Bool ⟶ D n)
    (b : Bool) (a : A m) :
    readAlgebra (x ≫ WeilSpectrum.map (rep n) (rep m) u) b a = readAlgebra x b (u a) := by
  let := PolynomialLocus.scalarAlgebra W scalars Bool
  change ((rep m).homEquiv (x ≫ WeilSpectrum.map (rep n) (rep m) u) :
    PointHom scalars (A m) Bool) a b = _
  rw [homEquiv_comp_map]
  rfl

private theorem input_read (b : Bool) (i : Fin 3) :
    readAlgebra input b (gen 3 i) = TrivSqZeroExt.inr (entry b i) := by
  rw [read_gen, input, higherInfinitesimalsTuple.lift_coord]
  rfl

private theorem middle_left (b : Bool) :
    readAlgebra middle b (gen 2 0) = TrivSqZeroExt.inr (if b then 1 else 5) := by
  rw [read_map, g_gen_zero, map_add, input_read, input_read]
  cases b <;> rfl

private theorem middle_right (b : Bool) :
    readAlgebra middle b (gen 2 1) = TrivSqZeroExt.inr (if b then 3 else 6) := by
  rw [read_map, g_gen_one, map_mul, map_ofNat, input_read]
  cases b <;> rfl

private theorem successive_read (b : Bool) :
    readAlgebra successive b (gen 1 0) = TrivSqZeroExt.inr (if b then -1 else 4) := by
  rw [read_map, f_gen, map_sub, map_mul, map_ofNat, middle_left, middle_right]
  cases b <;> rfl

private theorem composed_read (b : Bool) :
    readAlgebra composed b (gen 1 0) = TrivSqZeroExt.inr (if b then -1 else 4) := by
  rw [read_map, AlgHom.comp_apply, f_gen]
  simp only [map_sub, map_mul, map_ofNat, g_gen_zero, g_gen_one, map_add, input_read]
  cases b <;> rfl

private def tail {n : ℕ} (x : Bool ⟶ D n) (i : Fin n) (b : Bool) : ℤ :=
  TrivSqZeroExt.snd ((x ≫ coord n i) b)

example : (tail middle 0 false, tail middle 1 false) = (5, 6) ∧
    (tail middle 0 true, tail middle 1 true) = (1, 3) := by
  simp only [tail, ← read_gen, middle_left, middle_right, TrivSqZeroExt.snd_inr]
  exact ⟨rfl, rfl⟩

example : (tail successive 0 false, tail successive 0 true) = (4, -1) := by
  simp only [tail, ← read_gen, successive_read, TrivSqZeroExt.snd_inr]
  rfl

example : (tail composed 0 false, tail composed 0 true) = (4, -1) := by
  simp only [tail, ← read_gen, composed_read, TrivSqZeroExt.snd_inr]
  rfl

example : toMiddle ≫ toEnd = direct := WeilSpectrum.map_comp (rep 3) (rep 2) (rep 1) g f

end WeilSpectrumThreeRankCompositionTest
