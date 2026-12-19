/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.IntervalCases

/-! # Two distinct failures of the Euler–Jacobi congruence -/

namespace MetaMathlibExt

/-- **The least Euler–Jacobi witnesses at 49141 and 75361 are five and seven.**
In the first case the half-power is neither sign; in the second it is $+1$ but the
Jacobi symbol is $-1$. All smaller positive bases pass at their respective moduli.

Source: K. Conrad, [*The Solovay–Strassen test*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/solovaystrassen.pdf),
Examples 2.3 and 2.4, p. 2. -/
public theorem least_euler_jacobi_witnesses_at_49141_and_75361 :
    let pass (a n : ℕ) := ((a:ZMod n)^((n-1)/2) = (jacobiSym a n:ZMod n))
    (∀ a : ℕ, 1 ≤ a → a < 5 → pass a 49141) ∧
    (5 : ZMod 49141)^24570 = 8163 ∧ jacobiSym 5 49141 = 1 ∧ Nat.Coprime 5 49141 ∧ ¬pass 5 49141 ∧
    (∀ a : ℕ, 1 ≤ a → a < 7 → pass a 75361) ∧
    (7 : ZMod 75361)^37680 = 1 ∧ jacobiSym 7 75361 = -1 ∧ Nat.Coprime 7 75361 ∧ ¬pass 7 75361 := by
  have p₁ (a : ℕ) (h : 1 ≤ a) (l : a < 5) :
      (a:ZMod 49141)^24570=(jacobiSym a 49141:ZMod 49141) := by
    interval_cases a <;> norm_num <;> decide +kernel
  have p₂ (a : ℕ) (h : 1 ≤ a) (l : a < 7) :
      (a:ZMod 75361)^37680=(jacobiSym a 75361:ZMod 75361) := by
    interval_cases a <;> norm_num <;> decide +kernel
  have j : jacobiSym 5 49141=1 := by norm_num
  have k : jacobiSym 7 75361= -1 := by norm_num
  refine ⟨p₁,by decide +kernel,j,by decide,?_,p₂,by decide +kernel,k,by decide,?_⟩
  · change (5:ZMod 49141)^24570 ≠ (jacobiSym 5 49141:ZMod 49141); rw [j]; decide +kernel
  · change (7:ZMod 75361)^37680 ≠ (jacobiSym 7 75361:ZMod 75361); rw [k]; decide +kernel

end MetaMathlibExt
