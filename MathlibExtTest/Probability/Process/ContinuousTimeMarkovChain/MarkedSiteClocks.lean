/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.MarkedSiteClocks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regression examples for finite marked site clocks -/

open Finset

namespace ProbabilityTheory.FiniteParticleSystem

private def initial : Unit → Fin 3 := fun _ => 0
private def rate (_ : Unit) (_ : Unit → Fin 3) (_ : Fin 3) : ℝ := 1

private theorem endpoint_one : lowerEndpoint rate 2 () initial (1 : Fin 3) = 0 := by
  have h : (univ.erase (0 : Fin 3)).filter (· < (1 : Fin 3)) = ∅ := by decide
  simp only [lowerEndpoint, initial, h, sum_empty]

private theorem endpoint_two : lowerEndpoint rate 2 () initial (2 : Fin 3) = 1 / 2 := by
  have h : (univ.erase (0 : Fin 3)).filter (· < (2 : Fin 3)) = {1} := by decide
  simp only [lowerEndpoint, initial, h, sum_singleton, rate]

-- The first interval is [0, 1/2); the next begins at 1/2.
example : Accepts rate 2 () initial (1 : Fin 3) 0 := by
  norm_num [Accepts, endpoint_one, initial, rate]

example : ¬ Accepts rate 2 () initial (1 : Fin 3) (1 / 2) := by
  norm_num [Accepts, endpoint_one, initial, rate]

example : Accepts rate 2 () initial (2 : Fin 3) (1 / 2) := by
  norm_num [Accepts, endpoint_two, initial, rate]

-- There are no updates at all with an empty list of rings.
example (ω : ClockInput Unit) : runRings rate 2 ω initial [] = initial := rfl

-- The first ring uses exactly one holding-time increment.
example (ω : ClockInput Unit) : ringTime ω () 0 = (ω () 0).1 := by
  simp [ringTime]

private def start : Fin 2 → Fin 2 := fun _ => 0
private def leftOn : Fin 2 → Fin 2 := Function.update start 0 1
private def bothOn : Fin 2 → Fin 2 := Function.update leftOn 1 1

-- The second site can switch only after the first. Self-rates do not count.
private def coupledRate (x : Fin 2) (η : Fin 2 → Fin 2) (s : Fin 2) : ℝ :=
  if s = η x then 99 else if x = 0 ∨ η 0 = 1 then 1 else 0

private def clock : ClockInput (Fin 2) := fun x _ => (if x = 0 then 1 else 2, 0)

private theorem finTwo_eq_one (s : Fin 2) (hs : s ≠ 0) : s = 1 := by
  fin_cases s <;> simp_all

private theorem step_of_accepts {x : Fin 2} {η : Fin 2 → Fin 2} {mark : ℝ}
    (hz : η x = 0) (h : Accepts coupledRate 2 x η 1 mark) :
    updateAt coupledRate 2 x η mark = Function.update η x 1 := by
  have hex : ∃ s, Accepts coupledRate 2 x η s mark := ⟨1, h⟩
  rw [updateAt, dif_pos hex]
  apply congrArg (Function.update η x)
  exact finTwo_eq_one _ (fun e => (Classical.choose_spec hex).1 (e.trans hz.symm))

private theorem step_left : updateAt coupledRate 2 0 start 0 = leftOn := by
  have h : (univ.erase (0 : Fin 2)).filter (· < (1 : Fin 2)) = ∅ := by decide
  apply step_of_accepts rfl
  norm_num [Accepts, lowerEndpoint, start, coupledRate, h]

private theorem step_right : updateAt coupledRate 2 1 leftOn 0 = bothOn := by
  have h : (univ.erase (0 : Fin 2)).filter (· < (1 : Fin 2)) = ∅ := by decide
  apply step_of_accepts (by simp [leftOn, start])
  norm_num [Accepts, lowerEndpoint, leftOn, start, coupledRate, h]

private theorem step_right_first : updateAt coupledRate 2 1 start 0 = start := by
  have hf : (univ.erase (0 : Fin 2)).filter (· < (1 : Fin 2)) = ∅ := by decide
  have hnone : ¬ ∃ s, Accepts coupledRate 2 1 start s 0 := by
    rintro ⟨s, hs⟩
    have he := finTwo_eq_one s hs.1
    subst s
    norm_num [Accepts, lowerEndpoint, start, coupledRate, hf] at hs
  rw [updateAt, dif_neg hnone]

-- The fold uses the current configuration, so reversing the rings changes the outcome.
example : runRings coupledRate 2 clock start [(0, 0), (1, 0)] = bothOn ∧
    runRings coupledRate 2 clock start [(1, 0), (0, 0)] = leftOn := by
  constructor
  · change updateAt coupledRate 2 1 (updateAt coupledRate 2 0 start 0) 0 = bothOn
    rw [step_left, step_right]
  · change updateAt coupledRate 2 0 (updateAt coupledRate 2 1 start 0) 0 = leftOn
    rw [step_right_first, step_left]

example : updateAt coupledRate 2 0 start (3 / 4) = start := by
  have hf : (univ.erase (0 : Fin 2)).filter (· < (1 : Fin 2)) = ∅ := by decide
  have hnone : ¬ ∃ s, Accepts coupledRate 2 0 start s (3 / 4) := by
    rintro ⟨s, hs⟩
    have he := finTwo_eq_one s hs.1
    subst s
    norm_num [Accepts, lowerEndpoint, start, coupledRate, hf] at hs
  rw [updateAt, dif_neg hnone]

example {onTime before : List (Fin 2 × ℕ)} (hOn : RingsThrough clock 1 onTime)
    (hBefore : RingsThrough clock (1 / 2) before) : (0, 0) ∈ onTime ∧ (0, 0) ∉ before := by
  constructor
  · exact (hOn.2 (0, 0)).2 (by norm_num [ringTime, clock])
  · intro hm
    have ht := ((hBefore.2 (0, 0)).1 hm).2
    norm_num [ringTime, clock] at ht

private def rowRate (x : Fin 2) (η : Fin 2 → Fin 2) (s : Fin 2) : ℝ :=
  if s = η x then 10 else if x = 0 then 2 else 3

private def rightOn : Fin 2 → Fin 2 := Function.update start 1 1

-- A row counts the two single-site changes but neither self-updates nor two-site changes.
example : rateMatrix rowRate start leftOn = 2 ∧ rateMatrix rowRate start rightOn = 3 ∧
    rateMatrix rowRate start bothOn = 0 ∧ rateMatrix rowRate start start = -5 := by
  have he : univ.erase (0 : Fin 2) = {1} := by decide
  have hl : start ≠ leftOn := by decide
  have hr : start ≠ rightOn := by decide
  have hb : start ≠ bothOn := by decide
  have hlr : leftOn ≠ rightOn := by decide
  have hlb : leftOn ≠ bothOn := by decide
  have hrb : rightOn ≠ bothOn := by decide
  have h0 : start 0 = 0 := rfl
  have h1 : start 1 = 0 := rfl
  have hu0 : Function.update start (0 : Fin 2) 1 = leftOn := rfl
  have hu1 : Function.update start (1 : Fin 2) 1 = rightOn := rfl
  norm_num [rateMatrix, rowRate, Fin.sum_univ_two, he, h0, h1, hu0, hu1, hl, hr, hb,
    hlr, Ne.symm hlr, hlb, hrb]

end ProbabilityTheory.FiniteParticleSystem
