/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UniformRandomInjection

/-! Concrete all-in probabilities for two distinct draws from three points. -/

open scoped ENNReal

private instance : Nonempty (Fin 2 ↪ Fin 3) :=
  ⟨⟨fun i => ⟨i.val, i.isLt.trans (by decide)⟩,
    fun _ _ h => Fin.ext (congrArg (fun j : Fin 3 => j.val) h)⟩⟩

/-- A singleton target cannot contain the image of two distinct draws. -/
example : PMF.uniformInjectionAllIn (T := Fin 2) ({0} : Finset (Fin 3)) = 0 := by
  rw [PMF.uniformInjectionAllIn_eq_descFactorial]
  simp [Nat.descFactorial_succ]

/-- Two target points admit two ordered injections out of the six equally likely injections. -/
example : PMF.uniformInjectionAllIn (T := Fin 2) ({0, 1} : Finset (Fin 3)) =
    (2 : ℝ≥0∞) / 6 := by
  rw [PMF.uniformInjectionAllIn_eq_descFactorial]
  have hc : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  rw [hc]
  norm_num [Nat.descFactorial_succ]

/-- The event is certain when all ambient points are allowed. -/
example : PMF.uniformInjectionAllIn (T := Fin 2) (Finset.univ : Finset (Fin 3)) = 1 := by
  rw [PMF.uniformInjectionAllIn_eq_descFactorial]
  norm_num [Nat.descFactorial_succ]
  exact ENNReal.div_self (by norm_num) (by simp)
