/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.ProtractedSpeciationCPP
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Boundary and parameter checks for protracted speciation -/

@[expose] public section

open ProtractedSpeciation Real Set

-- In the subcritical example the characteristic polynomial is (s+3)(s+1).
example (s : ℝ) : s ^ 2 + (2 + (1 + 2) - 1) * s + (1 + 2) * 2 - 1 * 2 - 1 * 1 =
    (s + 3) * (s + 1) := by ring

example (t : ℝ) : goodScaleFormula 1 1 2 2 (-3) (-1) t =
    4 / 3 + exp (-3 * t) / 6 - exp (-t) / 2 := by
  norm_num [goodScaleFormula]
  ring

-- At b=λ=m=d=1 the characteristic polynomial is s(s+2), not a two-pole formula.
example (t : ℝ) : goodScaleFormula 1 1 1 1 (-2) 0 t =
    1 + (exp (-2 * t) - 1 + 2 * t) / 4 := by
  norm_num [goodScaleFormula]
  ring

-- With births and maturation at rate one and no deaths, the no-good probability is
-- 2/(1+exp(2t)). Feed this actual ODE trajectory into the uniqueness theorem.
example (t : ℝ) (ht : 0 ≤ t) :
    goodInverseTail (fun _ => 1) (fun s => 2 / (1 + exp (2 * s))) t =
      (exp t + exp (-t)) / 2 := by
  let p (s : ℝ) := 2 / (1 + exp (2 * s))
  have hp (s : ℝ) : HasDerivAt p (-(1 + 0 + 1) * p s + 1 * 0 + 0 + 1 * p s ^ 2) s := by
    have hden : 1 + exp (2 * s) ≠ 0 := by positivity
    have hd := (((hasDerivAt_id s).const_mul 2).exp).const_add 1
    apply ((hasDerivAt_const s (2 : ℝ)).div hd hden).congr_deriv
    dsimp [p]; field_simp; ring
  have h := goodInverseTail_eq_formula (b := 1) (l := 1) (m := 0) (d := 0)
    (α := -1) (β := 1) (p := p) (q := fun _ => 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [p]) rfl (fun s _ => (hp s).hasDerivWithinAt)
    (fun s _ => by simpa using hasDerivWithinAt_const s (Ici 0) (0 : ℝ)) ht
  rw [h]
  norm_num [goodScaleFormula]
  ring

-- The incorrect incipient terminal probability is realized by a continuous trial function.
example : ¬ EqOn (goodInverseTail (fun _ => 1) (fun _ => 0))
    (goodScaleFormula 1 1 2 2 (-3) (-1)) (Ici 0) :=
  (printed_initial_value_contradiction continuousOn_const rfl).2.2

-- Extinction is not a search for an arbitrary matching descendant: the later match loses.
example : representative 2 false [1, 4] (fun x : ℕ => x % 2) = none := by decide
example : representative 2 false [4, 1] (fun x : ℕ => x % 2) = some 4 := by decide
example : representative 2 true [] (fun x : ℕ => x % 2) = some 2 := by decide

-- A good tip whose age equals maturity already marks the excursion. With a single
-- always-shallow excursion type, the first block ends immediately with probability one.
example : (MeasureTheory.Measure.infinitePi (fun _ : ℕ => MeasureTheory.Measure.dirac (0 : ℝ)))
    {w | ∃ n : ℕ, (w n < 1 ∧ w n ≤ 0) ∧ ∀ k < n, w k < 1 ∧ 0 < w k} = 1 := by
  have h := representative_block_law (MeasureTheory.Measure.dirac (0 : ℝ)) id (fun _ => 0)
    (fun x _ => x) (fun _ _ => 0) 1
    (by
      convert (measurableSet_Iio (a := (1 : ℝ))).inter (measurableSet_Iic (a := 0)) using 1
      ext x; simp; exact fun hx => lt_of_le_of_lt hx zero_lt_one)
    (by
      convert (measurableSet_Iio (a := (1 : ℝ))).inter (measurableSet_Ioi (a := 0)) using 1
      ext x; simp)
  simpa [MeasureTheory.Measure.dirac_apply, Set.indicator] using h

-- Equality at the last newly visited ancestor is success, not failure.
example : ¬ (∀ i ≤ 1, (0 : ℝ) < (if i = 1 then 0 else 1)) := by
  intro h
  exact lt_irrefl 0 (by simpa using h 1 le_rfl)
