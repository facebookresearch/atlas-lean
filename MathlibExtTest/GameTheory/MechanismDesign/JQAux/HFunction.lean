/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQAux.HFunction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Examples of the auxiliary function `H(s, p)`

* **Values.** `H(0, 2) = ln (1/2) + 1/2`, which `jqH_neg` makes negative. The bound also applies
  at the endpoint `s = 1/√3`.
* **Controls.** `H(2, 3) = ln (10/9) > 0`, so the restriction on `s` cannot be dropped: at
  `p = 1 + s` the rational term vanishes. `H(0, 1) = 0`, so the strict inequality fails at `p = 1`.
  Below `p = 1` the definition's conventions `ln x = ln |x|` and `a / 0 = 0` apply:
  `H(0, 1/2) = 2`, so `H(0, 1/2) < 0` is false.
* **Use.** A client deriving `H(r₀, β) ≥ 0` from `r₀ ∈ [0, 1/√3]` and `β > 1` reaches a
  contradiction, as the proof of Lemma 11 of Jin, Lu, Qi, Tang and Xiao does. The facts about
  `1/√3` that such a client needs follow from Mathlib. -/

open Real Set
open MathlibExt.GameTheory.MechanismDesign.JQAux

/-! ### Values -/

example : jqH 0 2 = log (1 / 2) + 1 / 2 := by
  norm_num [jqH]

example : log (1 / 2) + 1 / 2 < 0 := by
  have h := jqH_neg (s := 0) (p := 2) ⟨le_rfl, by positivity⟩ (by norm_num)
  have e : jqH 0 2 = log (1 / 2) + 1 / 2 := by norm_num [jqH]
  linarith

example : jqH (1 / √3) 3 < 0 :=
  jqH_neg ⟨by positivity, le_rfl⟩ (by norm_num)

/-! ### Controls -/

-- Outside `[0, 1/√3]` the sign can flip: `H(2, 3) = ln (2/3) + ln (5/3) = ln (10/9) > 0`.
example : 0 < jqH 2 3 := by
  have h : jqH 2 3 = log (10 / 9) := by
    unfold jqH
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h]
  exact Real.log_pos (by norm_num)

-- At `p = 1` the strict inequality fails: `H(0, 1) = 0`.
example : jqH 0 1 = 0 := by
  norm_num [jqH]

-- Below `p = 1`: `ln (1 - 2) = ln |-1| = 0`, so `H(0, 1/2) = (-1/2) (-2 + 2 - 4) = 2`.
example : jqH 0 (1 / 2) = 2 := by
  norm_num [jqH]

example : ¬ jqH 0 (1 / 2) < 0 := by
  norm_num [jqH]

/-! ### Use by a client -/

example {r₀ β : ℝ} (hr₀ : r₀ ∈ Icc 0 (1 / √3)) (hβ : 1 < β) (h : 0 ≤ jqH r₀ β) : False :=
  absurd h (not_le.2 (jqH_neg hr₀ hβ))

-- The definition unfolds in an importing file.
example (s p : ℝ) :
    jqH s p =
      log (1 - 1 / p) + log (1 + s / p) + (p - (1 + s)) * (1 / (p - 1) + 1 / (p + s) - 2 / p) :=
  rfl

example : (1 / √3) ^ 2 = 1 / 3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

example : 0 < 1 / √3 := by positivity

example : 1 / √3 < 1 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 : 0 < √3 := by positivity
  rw [div_lt_one h0]
  nlinarith

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQAux.jqH_neg' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jqH_neg
