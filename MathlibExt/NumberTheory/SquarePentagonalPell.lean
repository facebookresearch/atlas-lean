/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PolygonalNumber
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Square pentagonal numbers as a congruence class of Pell solutions

## References

* K. Conrad, [*Pell's Equation, I*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn1.pdf#page=4),
  §3, exercise after Example 3.2, p. 4.
-/

namespace Nat

private theorem pentagonal_double (m : ℕ) : 2 * polygonalNumber 5 m + m = 3 * m ^ 2 := by
  have H := polygonalNumber_four m
  simp only [polygonalNumber_eq, show 4 - 2 = 2 by decide, show 5 - 2 = 3 by decide] at H ⊢
  omega

private theorem pell_six_even {x y : ℕ} (h : x ^ 2 = 6 * y ^ 2 + 1) : y % 2 = 0 := by
  have H : ∀ a b : ZMod 4, a ^ 2 = 6 * b ^ 2 + 1 → b.val % 2 = 0 := by decide
  have := H x y (by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 4) h)
  simpa [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] using this

/-- **Square pentagonal numbers and positive Pell solutions.** The map $(m,k)\mapsto(6m-1,2k)$
is a bijection from positive solutions of $P_m=k^2$ to positive solutions of $x^2-6y^2=1$
with $x\equiv5\pmod6$. Its inverse is $(x,y)\mapsto((x+1)/6,y/2)$.

Source: posed as an exercise in K. Conrad, [*Pell's Equation, I*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn1.pdf#page=4),
§3, exercise after Example 3.2, p. 4. -/
@[expose] public def squarePentagonalPellEquiv :
    {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ polygonalNumber 5 p.1 = p.2 ^ 2} ≃
    {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 = 6 * p.2 ^ 2 + 1 ∧ p.1 % 6 = 5} where
  toFun := fun ⟨⟨m, k⟩, hm, hk, he⟩ ↦ ⟨(6 * m - 1, 2 * k), by
    refine ⟨by omega, by omega, ?_, by omega⟩
    have H := pentagonal_double m; rw [he] at H
    have e : 6 * m - 1 + 1 = 6 * m := by omega
    nlinarith [congrArg (fun n : ℕ ↦ n ^ 2) e]⟩
  invFun := fun ⟨⟨x, y⟩, hx, hy, he, hx₅⟩ ↦ ⟨((x + 1) / 6, y / 2), by
    have hy₂ := pell_six_even he
    have ex : x + 1 = 6 * ((x + 1) / 6) := by omega
    have ey : y = 2 * (y / 2) := by omega
    refine ⟨by omega, by omega, ?_⟩
    nlinarith [pentagonal_double ((x + 1) / 6), congrArg (fun n : ℕ ↦ n ^ 2) ex,
      congrArg (fun n : ℕ ↦ n ^ 2) ey]⟩
  left_inv := by rintro ⟨⟨m, k⟩, hm, hk, he⟩; apply Subtype.ext; dsimp; congr 1 <;> omega
  right_inv := by
    rintro ⟨⟨x, y⟩, hx, hy, he, hx₅⟩; have := pell_six_even he
    apply Subtype.ext; dsimp; congr 1 <;> omega

end Nat
