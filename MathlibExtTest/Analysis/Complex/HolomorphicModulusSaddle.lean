/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HolomorphicModulusSaddle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Tests for saddles of the modulus of a holomorphic function

Through the law of `IsHolomorphicModulusSaddle`, on the whole plane:

* `1 + z ^ 2` has a simple saddle at `0` and `1 + z ^ 3` a double one;
* `1 + z ^ 2` has no double saddle at `0`; `0` is no saddle of any multiplicity of `z ^ 2`, which
  vanishes there, nor of `1 + z`, for which it is an ordinary point;
* no point is a saddle of multiplicity `0`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Complex.HolomorphicModulusSaddle

open WantedExt.Combinatorics.HolomorphicModulusSaddleWanted

/-- The derivatives of positive order of `z ↦ 1 + z ^ m` at `0`. -/
theorem iteratedDeriv_one_add_pow_zero {j : ℕ} (m : ℕ) (hj : 0 < j) :
    iteratedDeriv j (fun z : ℂ => 1 + z ^ m) 0 = if j = m then (m.factorial : ℂ) else 0 := by
  rw [iteratedDeriv_const_add hj, iteratedDeriv_fun_pow_zero (𝕜 := ℂ)]
  simp only [Nat.cast_ite, Nat.cast_zero]

/-- `z ↦ 1 + z ^ m` is holomorphic on the plane. -/
theorem differentiableOn_one_add_pow (m : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ => 1 + z ^ m) Set.univ := by
  fun_prop

/-- `0` is a simple saddle of `|1 + z ^ 2|`. -/
example : (IsHolomorphicModulusSaddle (fun z : ℂ => 1 + z ^ 2) Set.univ 0 1).1 := by
  refine (IsHolomorphicModulusSaddle _ _ _ _).2.2 ⟨isOpen_univ, Set.mem_univ _,
    differentiableOn_one_add_pow 2, le_rfl, by norm_num, fun j hj1 hjp => ?_, ?_⟩
  · rw [iteratedDeriv_one_add_pow_zero 2 (by omega)]
    simp [show j ≠ 2 by omega]
  · rw [iteratedDeriv_one_add_pow_zero 2 (by omega)]
    norm_num [Nat.factorial]

/-- `0` is a double saddle of `|1 + z ^ 3|`. -/
example : (IsHolomorphicModulusSaddle (fun z : ℂ => 1 + z ^ 3) Set.univ 0 2).1 := by
  refine (IsHolomorphicModulusSaddle _ _ _ _).2.2 ⟨isOpen_univ, Set.mem_univ _,
    differentiableOn_one_add_pow 3, by norm_num, by norm_num, fun j hj1 hjp => ?_, ?_⟩
  · rw [iteratedDeriv_one_add_pow_zero 3 (by omega)]
    simp [show j ≠ 3 by omega]
  · rw [iteratedDeriv_one_add_pow_zero 3 (by omega)]
    norm_num [Nat.factorial]

/-- `0` is not a double saddle of `|1 + z ^ 2|`: its second derivative there is `2`. -/
example : ¬ (IsHolomorphicModulusSaddle (fun z : ℂ => 1 + z ^ 2) Set.univ 0 2).1 := by
  intro h
  have h2 := ((IsHolomorphicModulusSaddle _ _ _ _).2.1 h).2.2.2.2.2.1 2 (by norm_num) le_rfl
  rw [iteratedDeriv_one_add_pow_zero 2 (by omega)] at h2
  norm_num [Nat.factorial] at h2

/-- `0`, a zero of `z ^ 2`, is not a saddle of `|z ^ 2|` of any multiplicity. -/
example (p : ℕ) : ¬ (IsHolomorphicModulusSaddle (fun z : ℂ => z ^ 2) Set.univ 0 p).1 := by
  intro h
  exact ((IsHolomorphicModulusSaddle _ _ _ _).2.1 h).2.2.2.2.1 (by norm_num)

/-- `0`, an ordinary point of `1 + z`, is not a saddle of `|1 + z|` of any multiplicity. -/
example (p : ℕ) : ¬ (IsHolomorphicModulusSaddle (fun z : ℂ => 1 + z ^ 1) Set.univ 0 p).1 := by
  intro h
  obtain ⟨-, -, -, hp, -, hvanish, -⟩ := (IsHolomorphicModulusSaddle _ _ _ _).2.1 h
  have h1 := hvanish 1 le_rfl hp
  rw [iteratedDeriv_one_add_pow_zero 1 (by omega)] at h1
  norm_num at h1

/-- No point is a saddle of multiplicity `0`. -/
example (F : ℂ → ℂ) (s : Set ℂ) (ζ : ℂ) : ¬ (IsHolomorphicModulusSaddle F s ζ 0).1 :=
  fun h => absurd ((IsHolomorphicModulusSaddle F s ζ 0).2.1 h).2.2.2.1 (by norm_num)

end MathlibExtTest.Analysis.Complex.HolomorphicModulusSaddle
