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

private lemma all_eq_two_sub_exp (t : ℝ) : allScaleFormula 1 1 2 2 (-3) (-1) t =
    2 - exp (-t) := by
  norm_num [allScaleFormula]
  ring

-- For all extant species at these rates the two founder extinction probabilities coincide.
-- Instantiate the general theorem with their actual trajectory, not just coefficient identities.
example (t : ℝ) (ht : 0 ≤ t) :
    inverseTailFromAbsence (fun _ => 1) (fun u => 1 - exp (-u) / (2 - exp (-u))) t =
      2 - exp (-t) := by
  let q (u : ℝ) := 1 - exp (-u) / (2 - exp (-u))
  have sol (s : ℝ) (hs : 0 ≤ s) : HasDerivAt q (2 - 3 * q s + q s ^ 2) s := by
    have hle : exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
    have hden : (2 : ℝ) - exp (-s) ≠ 0 := by linarith
    have he : HasDerivAt (fun u : ℝ => exp (-u)) (-exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    apply ((he.fun_div (he.const_sub 2) hden).const_sub 1).congr_deriv
    dsimp [q]; field_simp; ring
  have h := allInverseTail_eq_formula (b := 1) (l := 1) (m := 2) (d := 2)
    (α := -3) (β := -1) (p := q) (q := q) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [q]) (by norm_num [q])
    (fun s hs => (sol s hs).hasDerivWithinAt.congr_deriv (by ring))
    (fun s hs => (sol s hs).hasDerivWithinAt.congr_deriv (by ring)) ht
  exact h.trans (all_eq_two_sub_exp t)

example : derivWithin (allScaleFormula 1 1 2 2 (-3) (-1)) (Ici 0) 0 = 1 ∧
    derivWithin (goodScaleFormula 1 1 2 2 (-3) (-1)) (Ici 0) 0 = 0 := by
  have he : HasDerivAt (fun s : ℝ => 2 - exp (-s)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp.const_sub 2)
  exact ⟨(he.hasDerivWithinAt.congr_of_mem (fun t _ => all_eq_two_sub_exp t) le_rfl).derivWithin
    (uniqueDiffOn_Ici 0 0 le_rfl),
    (printed_initial_value_contradiction (p := fun _ => 0) continuousOn_const rfl).1⟩

-- At b=λ=m=d=1 the characteristic polynomial is s(s+2), not a two-pole formula.
example (t : ℝ) : goodScaleFormula 1 1 1 1 (-2) 0 t =
    1 + (exp (-2 * t) - 1 + 2 * t) / 4 := by
  norm_num [goodScaleFormula]
  ring

-- With births and maturation at rate one and no deaths, the no-good probability is
-- 2/(1+exp(2t)). Feed this actual ODE trajectory into the uniqueness theorem.
example (t : ℝ) (ht : 0 ≤ t) :
    inverseTailFromAbsence (fun _ => 1) (fun s => 2 / (1 + exp (2 * s))) t =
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
example : ¬ EqOn (inverseTailFromAbsence (fun _ => 1) (fun _ => 0))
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

-- J=1: ancestor zero has U=1>A=0; only the last ancestor, with U=x, can mark.
-- At the supported excursion x=0 it marks by equality, and the block succeeds with mass one.
example : (MeasureTheory.Measure.infinitePi (fun _ : ℕ => MeasureTheory.Measure.dirac (0 : ℝ)))
    {w | ∃ n : ℕ, (w n < 1 ∧ w n ≤ 0) ∧ ∀ k < n, w k < 1 ∧ 0 < w k} = 1 := by
  let U (x : ℝ) (i : ℕ) := if i = 1 then x else 1
  have hit (x : ℝ) : (∃ i ≤ 1, U x i ≤ 0) ↔ x ≤ 0 := by
    constructor
    · rintro ⟨i, _, h⟩
      by_cases hi : i = 1
      · simpa [U, hi] using h
      · norm_num [U, hi] at h
    · exact fun h => ⟨1, le_rfl, by simpa [U] using h⟩
  have miss (x : ℝ) : (∀ i ≤ 1, 0 < U x i) ↔ 0 < x := by
    rw [← skipped_iff_all_immature 1 (U x) (fun _ => 0), hit, not_le]
  have h := representative_block_law (MeasureTheory.Measure.dirac (0 : ℝ)) id (fun _ => 1)
    U (fun _ _ => 0) 1
    (by
      simp only [id_eq, hit]
      exact (measurableSet_Iio (a := (1 : ℝ))).inter (measurableSet_Iic (a := 0)))
    (by
      simp only [id_eq, miss]
      exact (measurableSet_Iio (a := (1 : ℝ))).inter (measurableSet_Ioi (a := 0)))
  simpa [hit, miss, MeasureTheory.Measure.dirac_apply, Set.indicator] using h
