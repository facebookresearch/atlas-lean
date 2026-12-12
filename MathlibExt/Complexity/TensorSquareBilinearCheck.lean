/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExt.Complexity.HadamardTesting

open Finset
open scoped BigOperators

open Matrix
open scoped Matrix

private abbrev Bits (n : ℕ) := Fin n → ZMod 2
private lemma balanced {n : ℕ} (u : Bits n) (hu : u ≠ 0) :
    (𝔼 x : Bits n, if x ⬝ᵥ u ≠ 0 then (1 : ℝ) else 0) = 1 / 2 := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
  have one := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ hi
  let d : Bits n := Pi.single i 1
  let b (x : Bits n) : ℝ := if x ⬝ᵥ u ≠ 0 then 1 else 0
  have e : (𝔼 x, (1 - b x)) = 𝔼 x, b x := by
    apply Fintype.expect_equiv (Equiv.addRight d)
    intro x
    change 1 - b x = b (x + d)
    simp only [b,add_dotProduct,d,single_dotProduct,one_mul,one]
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (x ⬝ᵥ u) with h | h <;>
      simp [h,show (1+1 : ZMod 2) = 0 by decide]
  rw [expect_sub_distrib,Fintype.expect_const] at e
  change (𝔼 x, b x) = _; linarith

private lemma detects {n : ℕ} (D : Matrix (Fin n) (Fin n) (ZMod 2)) (hne : D ≠ 0) :
    1 / 4 ≤ 𝔼 x : Bits n, 𝔼 y : Bits n, if y ⬝ᵥ (D *ᵥ x) ≠ 0 then (1 : ℝ) else 0 := by
  obtain ⟨i,hi⟩ : ∃ i, D i ≠ 0 := by by_contra! h; exact hne (funext h)
  have b := balanced (D i) hi
  have row (x : Bits n) : (if x ⬝ᵥ D i ≠ 0 then (1 : ℝ) else 0) / 2 ≤
      𝔼 y : Bits n, if y ⬝ᵥ (D *ᵥ x) ≠ 0 then (1 : ℝ) else 0 := by
    split_ifs with h
    · have nz : D *ᵥ x ≠ 0 := fun e => h (by simpa [mulVec, dotProduct_comm] using congrFun e i)
      rw [balanced _ nz]
    · rw [zero_div]; exact expect_nonneg fun _ _ => by split <;> norm_num
  have le := expect_le_expect (s := univ) (fun x _ => row x)
  rw [← expect_div,b] at le
  linarith

/-- **Bilinear check for a tensor square.** Let $v\in\mathbb F_2^n$ and let $M$ be a claimed
matrix over $\mathbb F_2$ for $vv^\top$. Independently sample uniform $x,y\in\mathbb F_2^n$ and
compare $(y^\top v)(v^\top x)$ with $y^\top Mx$, computing modulo $2$. If the claim is correct the
check always accepts.
Otherwise it rejects with probability at least $1 / 4$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 7.18(a–b), pp. 197–198, asks for the nonzero bilinear-form test and
the $1$ versus at-most-$3/4$ acceptance bounds for a claimed tensor square over the binary
field. These bounds are proved here. -/
theorem tensor_square_test {n : ℕ} (v : Fin n → ZMod 2) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    let reject := 𝔼 x : Fin n → ZMod 2, 𝔼 y : Fin n → ZMod 2,
      if y ⬝ᵥ (M *ᵥ x) ≠ (y ⬝ᵥ v) * (v ⬝ᵥ x) then (1 : ℝ) else 0
    (M = vecMulVec v v → reject = 0) ∧ (M ≠ vecMulVec v v → 1 / 4 ≤ reject) := by
  intro reject
  have factor (y x : Bits n) : y ⬝ᵥ (vecMulVec v v *ᵥ x) = (y ⬝ᵥ v) * (v ⬝ᵥ x) := by
    rw [vecMulVec_mulVec, dotProduct_smul]; simp [mul_comm]
  constructor
  · rintro rfl; simp [reject,factor]
  · intro ne
    have h := detects (M - vecMulVec v v) (sub_ne_zero.mpr ne)
    simpa [reject, sub_mulVec, dotProduct_sub, factor, sub_ne_zero] using h

end MathlibExt.Complexity.HadamardTesting
