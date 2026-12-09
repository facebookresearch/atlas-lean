/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.MatrixProductNumbers

/-!
# Tests for the injective matrix-product numbers of reads
-/

open Matrix

/-- Non-vacuity: the source's weight matrix `!![1, √3; √2, √5]` has the entries `1, √2, √3, √5`,
in the order that the transposition of `1` and `2` gives. -/
theorem source_weight :
    ∃ σ : Equiv.Perm (Fin 4), !![(1 : ℝ), √3; √2, √5] =
      !![![1, √2, √3, √5] (σ 0), ![1, √2, √3, √5] (σ 1);
        ![1, √2, √3, √5] (σ 2), ![1, √2, √3, √5] (σ 3)] := by
  refine ⟨Equiv.swap 1 2, ?_⟩
  have h0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have h3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  rw [h0, h3, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rfl

/-- `M_1 = M_0ᵀ`, as the first clause states. -/
example : !![(1 : ℤ), 1; 0, 1] = Matrix.transpose !![(1 : ℤ), 0; 1, 1] :=
  (product_numbers_injective (α := Unit) _ source_weight).1

/-- Proposition 1: the strings `10` and `01` give the distinct products `M_1 M_0 = !![2, 1; 1, 1]`
and `M_0 M_1 = !![1, 1; 1, 2]`. -/
example :
    ([true, false].map fun b : Bool => if b then !![(1 : ℤ), 1; 0, 1] else !![1, 0; 1, 1]).prod =
      !![2, 1; 1, 1] ∧
    ([false, true].map fun b : Bool => if b then !![(1 : ℤ), 1; 0, 1] else !![1, 0; 1, 1]).prod =
      !![1, 1; 1, 2] ∧
    ([true, false].map fun b : Bool => if b then !![(1 : ℤ), 1; 0, 1] else !![1, 0; 1, 1]).prod ≠
      ([false, true].map fun b : Bool => if b then !![(1 : ℤ), 1; 0, 1] else !![1, 0; 1, 1]).prod :=
  ⟨by decide, by decide,
    (product_numbers_injective (α := Unit) _ source_weight).2.1.ne (by decide)⟩

/-- Proposition 1 across lengths: the string `0` and the empty string give distinct products. -/
example :
    ([false].map fun b : Bool => if b then !![(1 : ℤ), 1; 0, 1] else !![1, 0; 1, 1]).prod ≠
      ([].map fun b : Bool => if b then !![(1 : ℤ), 1; 0, 1] else !![1, 0; 1, 1]).prod :=
  (product_numbers_injective (α := Unit) _ source_weight).2.1.ne (by decide)

/-- Proposition 2: with the source's weights, the integer matrices `!![1, 0; 0, 0]` and
`!![0, 1; 0, 0]` have distinct weighted traces. -/
example :
    (!![(1 : ℝ), √3; √2, √5] * (!![(1 : ℤ), 0; 0, 0]).map (Int.cast : ℤ → ℝ)).trace ≠
      (!![(1 : ℝ), √3; √2, √5] * (!![(0 : ℤ), 1; 0, 0]).map (Int.cast : ℤ → ℝ)).trace := by
  rw [Ne, ((product_numbers_injective (α := Unit) _ source_weight).2.2.1 _ _)]
  decide

/-- Proposition 2 needs its weights: for the matrix of ones, the integer matrices `!![1, 0; 0, 0]`
and `!![0, 1; 0, 0]` have the same weighted trace. -/
example :
    (!![(1 : ℝ), 1; 1, 1] * (!![(1 : ℤ), 0; 0, 0]).map (Int.cast : ℤ → ℝ)).trace =
      (!![(1 : ℝ), 1; 1, 1] * (!![(0 : ℤ), 1; 0, 0]).map (Int.cast : ℤ → ℝ)).trace := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  norm_num

/-- The corollary with a masked position: over the alphabet `Char`, the reads `AN` and `AC` of
length `2` have different numbers, since they differ at the masked position. -/
example :
    (fun x : Char => Real.log (!![(1 : ℝ), √3; √2, √5] *
        ((List.ofFn fun j => decide (![some 'A', none] j = some x)).map
          fun b : Bool => if b then !![(1 : ℤ), 1; 0, 1] else !![1, 0; 1, 1]).prod.map
            (Int.cast : ℤ → ℝ)).trace) ≠
      fun x : Char => Real.log (!![(1 : ℝ), √3; √2, √5] *
        ((List.ofFn fun j => decide (![some 'A', some 'C'] j = some x)).map
          fun b : Bool => if b then !![(1 : ℤ), 1; 0, 1] else !![1, 0; 1, 1]).prod.map
            (Int.cast : ℤ → ℝ)).trace := by
  rw [Ne, (product_numbers_injective _ source_weight).2.2.2 2]
  decide
