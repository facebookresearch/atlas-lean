/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.AdaptiveEventCount
import Mathlib.Tactic

/-! # Adaptive event-count checks -/

open ProbabilityTheory.AdaptiveCount Set Real
open scoped ENNReal

namespace MathlibExtTest.Probability.AdaptiveCount

private noncomputable def fair : PMF Bool := PMF.ofFintype (fun _ ↦ (2 : ℝ≥0∞)⁻¹) (by
  rw [Fintype.sum_bool]
  exact ENNReal.inv_two_add_inv_two)

private lemma fair_mass (b : Bool) : fair b = (2 : ℝ≥0∞)⁻¹ := PMF.ofFintype_apply ..

-- A failure on the first toss forces a failure on the second. No independence of tosses.
private noncomputable def gated (i : Fin 2) (h : Fin i → Bool) : PMF Bool :=
  if hi : i.val = 0 then fair else if h ⟨0, Nat.pos_of_ne_zero hi⟩ then fair else PMF.pure false

private def heads (i : Fin 2) (_ : Fin i → Bool) : Set Bool := {true}

example : (historyLaw gated 2 le_rfl).toOuterMeasure {h | successCount heads 2 le_rfl h = 2} =
    (4 : ℝ≥0∞)⁻¹ := by
  classical
  simp only [historyLaw, PMF.pure_bind, PMF.bind_map, PMF.toOuterMeasure_bind_apply,
    Function.comp_apply, PMF.toOuterMeasure_map_apply, tsum_fintype, Fintype.sum_bool]
  norm_num [gated, fair_mass, PMF.toOuterMeasure_apply_fintype, Fintype.sum_bool, Set.indicator,
    successCount, heads, Fin.snoc, Fin.lastCases, Fin.init, Fin.last, PMF.pure_apply]
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num))]; norm_num

-- Both conditional probabilities are at most one half; the count need not be binomial.
example : (historyLaw gated 2 le_rfl).toOuterMeasure {h | 2 ≤ (successCount heads 2 le_rfl h : ℝ)}
    ≤ ENNReal.ofReal (exp (-1)) := by
  let p : Fin 2 → Icc (0 : ℝ) 1 := fun _ ↦ ⟨1/2, by norm_num⟩
  have hu := (tail_bounds gated heads p (ε := 1) (by norm_num)).1
  have hh (i : Fin 2) (h : Fin i → Bool) :
      ((gated i h).toOuterMeasure (heads i h)).toReal ≤ (p i : ℝ) := by
    rw [heads, PMF.toOuterMeasure_apply_singleton]
    unfold gated; split_ifs <;> norm_num [p, fair_mass, PMF.pure_apply]
  have h := hu (fun i h _ ↦ hh i h)
  norm_num [p, Fin.sum_univ_two] at h ⊢; exact h

-- Only supported histories enter the hypothesis: here a first head cannot occur, and its
-- specified second-step law would violate the lower bound there. The success event is selected
-- from the actual prefix, not fixed independently of it.
private noncomputable def forced (i : Fin 2) (_ : Fin i → Bool) := PMF.pure (i.val != 0)

private def switchEvent (i : Fin 2) (h : Fin i → Bool) : Set Bool :=
  if hi : i.val = 0 then {false} else {!(h ⟨0, Nat.pos_of_ne_zero hi⟩)}

example : (historyLaw forced 2 le_rfl).toOuterMeasure
    {h | (successCount switchEvent 2 le_rfl h : ℝ) ≤ 1} ≤ ENNReal.ofReal (exp (-1)) := by
  let p : Fin 2 → Icc (0 : ℝ) 1 := fun _ ↦ ⟨1, by norm_num⟩
  have hlo := (tail_bounds forced switchEvent p (ε := 1) (by norm_num)).2
  have hh (i : Fin 2) (h : Fin i → Bool) (hh : historyLaw forced i i.isLt.le h ≠ 0) :
      (p i : ℝ) ≤ ((forced i h).toOuterMeasure (switchEvent i h)).toReal := by
    fin_cases i
    · simp [forced, switchEvent, p]
    · have he : h = Fin.snoc (Fin.elim0 : Fin 0 → Bool) false := by
        simpa [historyLaw, forced, PMF.map, PMF.pure_bind, PMF.pure_apply] using hh
      subst h; simp [forced, switchEvent, p, Fin.snoc]
  have h := hlo hh
  norm_num [p, Fin.sum_univ_two] at h ⊢; exact h

-- The horizon can be zero even if the alphabet itself is empty.
example (K : (i : Fin 0) → (Fin i → Empty) → PMF Empty)
    (E : (i : Fin 0) → (Fin i → Empty) → Set Empty) :
    (historyLaw K 0 le_rfl).toOuterMeasure {h | successCount E 0 le_rfl h = 0} = 1 := by
  simp [historyLaw, successCount]; exact Subsingleton.elim ..

end MathlibExtTest.Probability.AdaptiveCount
