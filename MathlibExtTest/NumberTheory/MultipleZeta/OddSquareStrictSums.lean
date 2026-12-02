/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.ZetaValues
import MathlibExt.NumberTheory.MultipleZeta.OddSquareStrictSums

/-! # Tests for nested sums of reciprocal odd squares -/

open MetaMathlibExt MultipleZeta

-- The empty tuple contributes exactly one term, with an empty product.
example :
    ∑' m : StrictDecreasingTuple 0, ∏ j, ((2 * ((m.toFun j : ℕ) : ℝ) - 1) ^ 2)⁻¹ = 1 := by
  rw [tsum_eq_single StrictDecreasingTuple.empty]
  · simp
  · intro m hm
    exact (hm m.eq_empty).elim

private theorem strictAnti_fin_one (f : Fin 1 → ℕ+) : StrictAnti f := by
  intro i j hij
  rw [Subsingleton.elim i j] at hij
  exact (lt_irrefl j hij).elim

-- Independently evaluate the depth-one sum by subtracting the even terms of the Basel series.
private theorem strict_one :
    ∑' m : StrictDecreasingTuple 1, ∏ j, ((2 * ((m.toFun j : ℕ) : ℝ) - 1) ^ 2)⁻¹ =
      Real.pi ^ 2 / 8 := by
  let e : ℕ ≃ StrictDecreasingTuple 1 :=
    { toFun := fun n => StrictDecreasingTuple.ofFun (fun _ => n.succPNat) (strictAnti_fin_one _)
      invFun := fun m => (m.toFun 0).natPred
      left_inv := fun n => by simp
      right_inv := fun m => StrictDecreasingTuple.ext_toFun (funext fun j => by
        dsimp only
        rw [StrictDecreasingTuple.toFun_ofFun, Subsingleton.elim j 0]
        exact PNat.succPNat_natPred _) }
  let f (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 2
  have he : HasSum (fun n : ℕ => f (2 * n)) ((1 / 4) * (Real.pi ^ 2 / 6)) := by
    refine (hasSum_zeta_two.mul_left (1 / 4)).congr_fun fun n => ?_
    simp only [f, Nat.cast_mul, Nat.cast_ofNat, mul_pow, one_div, mul_inv]
    norm_num
  have hi : Function.Injective (fun n : ℕ => 2 * n + 1) :=
    (add_left_injective 1).comp (mul_right_injective₀ (by decide))
  have ho : Summable (fun n : ℕ => f (2 * n + 1)) := hasSum_zeta_two.summable.comp_injective hi
  have h := (he.even_add_odd ho.hasSum).unique hasSum_zeta_two
  have hOdd : (∑' n : ℕ, f (2 * n + 1)) = Real.pi ^ 2 / 8 := by linarith
  rw [← e.tsum_eq, ← hOdd]
  refine tsum_congr fun n => ?_
  rw [Fin.prod_univ_one]
  have hn : (e n).toFun 0 = n.succPNat := by
    change (StrictDecreasingTuple.ofFun (fun _ => n.succPNat) (strictAnti_fin_one _)).toFun 0 = _
    rw [StrictDecreasingTuple.toFun_ofFun]
  rw [hn]
  simp only [f, Nat.succPNat_coe, Nat.cast_succ, Nat.cast_mul, one_div]
  congr 2
  ring

-- A concrete depth-two tuple pairs the odd squares 25 and 9, not 25 and 25.
example :
    ∃ m : StrictDecreasingTuple 2, m.toFun 0 = 3 ∧ m.toFun 1 = 2 ∧
      (∏ j, ((2 * ((m.toFun j : ℕ) : ℝ) - 1) ^ 2)⁻¹) = (1 : ℝ) / 225 := by
  refine ⟨StrictDecreasingTuple.ofFun (fun j => if j = 0 then 3 else 2) (by decide), ?_⟩
  norm_num [Fin.prod_univ_two]

-- A client can use the public formula with no access to its private proof helpers.
example :
    ∑' m : StrictDecreasingTuple 2, ∏ j, ((2 * ((m.toFun j : ℕ) : ℝ) - 1) ^ 2)⁻¹ =
      Real.pi ^ 4 / 384 := by
  calc
    _ = (Real.pi / 2) ^ (2 * (2 : ℕ)) / (2 * (2 : ℕ)).factorial := by
      simpa only [StrictDecreasingTuple.toFun_eq_val] using tsum_strictDecreasing_prod_inv_odd_sq_eq 2
    _ = _ := by norm_num [Nat.factorial]; ring

-- The weak empty tuple also contributes exactly one term.
example :
    ∑' m : WeaklyDecreasingTuple 0, ∏ j, ((2 * ((m.toFun j : ℕ) : ℝ) - 1) ^ 2)⁻¹ = 1 := by
  rw [tsum_eq_single WeaklyDecreasingTuple.empty]
  · simp
  · intro m hm
    exact (hm m.eq_empty).elim

-- At depth one, reindex by the strict tuples, whose sum was computed from Basel above.
example :
    ∑' m : WeaklyDecreasingTuple 1, ∏ j, ((2 * ((m.toFun j : ℕ) : ℝ) - 1) ^ 2)⁻¹ =
      Real.pi ^ 2 / 8 := by
  let e : StrictDecreasingTuple 1 ≃ WeaklyDecreasingTuple 1 :=
    { toFun := fun m => WeaklyDecreasingTuple.ofFun m.toFun m.strictAnti_toFun.antitone
      invFun := fun m => StrictDecreasingTuple.ofFun m.toFun (strictAnti_fin_one _)
      left_inv := fun m => StrictDecreasingTuple.ext_toFun (by simp)
      right_inv := fun m => WeaklyDecreasingTuple.ext_toFun (by simp) }
  rw [← e.tsum_eq]
  simpa only [e, Equiv.coe_fn_mk, WeaklyDecreasingTuple.toFun_ofFun] using strict_one

-- Weak tuples retain repeated indices: (3, 3) contributes 1/(25 · 25).
example :
    ∃ m : WeaklyDecreasingTuple 2, m.toFun 0 = 3 ∧ m.toFun 1 = 3 ∧
      (∏ j, ((2 * ((m.toFun j : ℕ) : ℝ) - 1) ^ 2)⁻¹) = (1 : ℝ) / 625 := by
  refine ⟨WeaklyDecreasingTuple.ofFun (fun _ => 3) antitone_const, ?_⟩
  norm_num [Fin.prod_univ_two]

-- A client at depth two uses the fourth derivative of secant, with the factorial 4!.
example :
    ∑' m : WeaklyDecreasingTuple 2, ∏ j, ((2 * ((m.toFun j : ℕ) : ℝ) - 1) ^ 2)⁻¹ =
      (Real.pi / 2) ^ 4 * iteratedDeriv 4 (fun x => (Real.cos x)⁻¹) 0 / 24 := by
  simpa [WeaklyDecreasingTuple.toFun_eq_val, Nat.factorial] using
    tsum_weaklyDecreasing_prod_inv_odd_sq_eq 2
