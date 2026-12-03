/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.AncestralHazards
import Domains.Biology.PopulationGenetics.StructuredCoalescent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Checks of lineage orientation, rate multiplicities, and defective event clocks -/

open Biology.Coalescent.AncestralHazards MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AncestralHazardsTest

private def sizes (i : Bool) (_ : ℝ) : ℝ := if i then 5 else 2
private noncomputable def fractions (i j : Bool) (_ : ℝ) : ℝ :=
  if i = j then 0 else if i then 1 / 7 else 1 / 3
private def counts (i : Bool) : ℕ := if i then 2 else 3
private def ab : Channel Bool := .inr ⟨(false, true), by decide⟩
private def ba : Channel Bool := .inr ⟨(true, false), by decide⟩

-- Reversing just the labels or just the size ratio cannot pass these checks.
example (t : ℝ) : eventRate sizes fractions counts ab t = 15 / 14 ∧
    eventRate sizes fractions counts ba t = 4 / 15 ∧
    eventRate sizes fractions counts (.inl false) t = 3 / 2 ∧
    eventRate sizes fractions counts (.inl true) t = 1 / 5 := by
  norm_num [eventRate, backwardRate, sizes, fractions, counts, ab, ba, Nat.choose]

example (t : ℝ) : eventRate sizes fractions (fun _ => 1) (.inl true) t = 0 ∧
    eventRate sizes fractions (fun _ => 0) ab t = 0 := by
  norm_num [eventRate, ab]

-- Equal sizes in coalescent time units: compare to the already defined island transition rates.
open MathlibExt.Biology.PopulationGenetics.StructuredCoalescent in
example (M t : ℝ) :
    let ν := fun (_ : Bool) (_ : ℝ) => (1 : ℝ)
    let m := fun (_ _ : Bool) (_ : ℝ) => M / 2
    eventRate ν m (fun _ => 2) ab t = rate 2 M .same .different ∧
    eventRate ν m (fun _ => 2) (.inl false) t = rate 2 M .same .coalesced ∧
    eventRate ν m (fun _ => 1) ab t + eventRate ν m (fun _ => 1) ba t =
      rate 2 M .different .same := by
  norm_num [ab, ba, eventRate, backwardRate, rate, Nat.choose]
  ring

-- A nonconstant age hazard from the production coalescence channel, starting at age two.
private noncomputable def pairHazard (ν : ℝ → ℝ) : ℝ → ℝ :=
  eventRate (fun _ : Unit => ν) (fun _ _ _ => 0) (fun _ => 2) (.inl ())

private theorem pairHazard_apply (ν : ℝ → ℝ) (s : ℝ) : pairHazard ν s = (ν s)⁻¹ := by
  norm_num [pairHazard, eventRate, Nat.choose, one_div]

private theorem critical_integral {t : ℝ} (ht : 2 ≤ t) :
    (∫ s in (2 : ℝ)..t, pairHazard id s) = Real.log (t / 2) := by
  simp_rw [pairHazard_apply, id_eq]
  exact integral_inv_of_pos (by norm_num) (by linarith)

-- Critical growth ν(t) = t: the survival is 2/t, not 1/t or exp(-(t-2)/t).
private theorem critical_survival {t : ℝ} (ht : 2 ≤ t) :
    survival (pairHazard id) 2 t = 2 / t := by
  rw [survival, critical_integral ht, Real.exp_neg, Real.exp_log (by positivity : 0 < t / 2)]
  exact inv_div _ _

example : eventDensity (pairHazard id) 2 4 = 1 / 8 := by
  norm_num [eventDensity, pairHazard_apply, critical_survival (by norm_num : (2 : ℝ) ≤ 4)]

/-- At the critical reciprocal-age hazard, the probability of never coalescing is zero. -/
public theorem critical_has_no_atom_at_infinity :
    volume {u | wait (eventRate (fun _ : Unit => id) (fun _ _ _ => 0) (fun _ => 2) (.inl ()))
      2 u = ⊤} = 0 := by
  change volume {u | wait (pairHazard id) 2 u = ⊤} = 0
  have hp : ∀ s ≥ 2, 0 ≤ pairHazard id s := fun s hs => by
    rw [pairHazard_apply, id_eq]; positivity
  have hi : ∀ t ≥ 2, IntervalIntegrable (pairHazard id) volume 2 t := by
    intro t ht
    simp_rw [funext (pairHazard_apply id), id_eq]
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    intro x hx
    rw [uIcc_of_le ht] at hx
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hx.1).ne'
  rw [volume_wait_top_of_tendsto hp hi (q := 0), ENNReal.ofReal_zero]
  apply Tendsto.congr' _ (tendsto_const_nhds.div_atTop (a := (2 : ℝ)) tendsto_id)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht using (critical_survival ht).symm

-- Here the absolute age s ≥ 2 enters the *receiving* size s². A single backward lineage
-- changes label with rate s⁻²; the clock has positive probability of never ringing.
private noncomputable def defective : ℝ → ℝ :=
  eventRate (fun (i : Bool) s => if i then 1 else s ^ 2)
    (fun i j _ => if i && !j then 1 else 0) (fun _ => 1) ab

private theorem defective_apply (s : ℝ) : defective s = (s ^ 2)⁻¹ := by
  simp [defective, eventRate, backwardRate, ab, one_div]

private theorem defective_int {t : ℝ} (ht : 2 ≤ t) :
    IntervalIntegrable defective volume 2 t := by
  rw [funext defective_apply]
  apply ContinuousOn.intervalIntegrable
  apply (continuousOn_id.pow 2).inv₀
  intro x hx
  rw [uIcc_of_le ht] at hx
  exact pow_ne_zero 2 (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hx.1).ne'

private theorem defective_integral {t : ℝ} (ht : 2 ≤ t) :
    (∫ s in (2 : ℝ)..t, defective s) = 1 / 2 - t⁻¹ := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => -s⁻¹) (f' := defective) (a := 2) (b := t) (fun x hx => ?_)
    (defective_int ht)
  · rw [he]; ring
  · rw [uIcc_of_le ht] at hx
    have hx0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hx.1).ne'
    apply ((hasDerivAt_id x).inv hx0).neg.congr_deriv
    rw [defective_apply]
    dsimp
    ring

example : volume {u | wait defective 2 u = ⊤} = ENNReal.ofReal (Real.exp (-(1 / 2))) := by
  apply volume_wait_top_of_finite_intensity (fun s _ => by rw [defective_apply]; positivity)
    (fun _ ht => defective_int ht)
  have hlim : Tendsto (fun t : ℝ => 1 / 2 - t⁻¹) atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub tendsto_inv_atTop_zero
  exact hlim.congr' ((eventually_ge_atTop (2 : ℝ)).mono (fun _ ht => (defective_integral ht).symm))

-- The non-event value is a real feature of the random variable, not just a limiting density.
example : wait defective 2 (1 : unitInterval) = ⊤ := by
  classical
  simp only [wait]
  split_ifs with h
  · obtain ⟨t, _, hu⟩ := h
    change (1 : ℝ) ≤ 1 - survival defective 2 t at hu
    exact False.elim (by linarith [show 0 < survival defective 2 t from Real.exp_pos _])
  · rfl

example : Fintype.card (Channel (Fin 3)) = 9 := by rw [card_channel]; decide

-- Racing four active channels from a nonzero age.
example :
    volume {u | ENNReal.ofReal 2 < nextWait (eventRate sizes fractions counts) 3 u} =
      ENNReal.ofReal (Real.exp
        (-(∑ e : Channel Bool, 2 * eventRate sizes fractions counts e 3))) := by
  have hconst (e : Channel Bool) (s : ℝ) :
      eventRate sizes fractions counts e s = eventRate sizes fractions counts e 3 := by
    rcases e with i | ⟨⟨i,j⟩, _⟩ <;> rfl
  have h := volume_nextWait_gt (rates := eventRate sizes fractions counts) (τ := 3) (t := 5)
    (fun e _ _ => eventRate_nonneg (fun i => by cases i <;> norm_num [sizes])
      (fun i j => by cases i <;> cases j <;> norm_num [fractions]) counts e)
    (fun e _ _ => by rw [funext (hconst e)]; exact intervalIntegrable_const) (by norm_num)
  have H (e : Channel Bool) : (∫ s in (3 : ℝ)..5, eventRate sizes fractions counts e s) =
      2 * eventRate sizes fractions counts e 3 := by
    rw [funext (hconst e), intervalIntegral.integral_const]
    norm_num
  simpa only [show (5 - 3 : ℝ) = 2 by norm_num, H] using h

-- Two interior uniform draws: the larger one is unreachable, whereas the smaller one has
-- already rung by age four. Both decisions use the same production generalized inverse.
private noncomputable def uniformCut (x : ℝ) (hx : 0 ≤ x) : unitInterval :=
  ⟨1 - Real.exp (-x), sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)),
    sub_le_self _ (Real.exp_pos _).le⟩

example :
    let q := uniformCut 1 zero_le_one
    wait defective 2 q = ⊤ := by
  intro q
  by_contra hf
  have he := integral_at_wait (τ := 2) (h := defective)
    (fun s _ => by rw [defective_apply]; positivity) (fun _ ht => defective_int ht) q hf
  rw [defective_integral (le_add_of_nonneg_right ENNReal.toReal_nonneg)] at he
  have hq : 1 - (q : ℝ) = Real.exp (-1) := by dsimp [q, uniformCut]; ring
  rw [hq, Real.log_exp, neg_neg] at he
  linarith [inv_nonneg.mpr (show 0 ≤ 2 + (wait defective 2 q).toReal by positivity)]

example :
    let q := uniformCut (1 / 4) (by norm_num)
    wait defective 2 q ≤ 2 := by
  intro q
  have h := wait_le_iff (h := defective) (fun s _ => by rw [defective_apply]; positivity)
    (fun _ ht => defective_int ht) (by norm_num : (2 : ℝ) ≤ 4) q
  norm_num [survival, defective_integral (by norm_num : (2 : ℝ) ≤ 4), q, uniformCut] at h
  exact h

-- The affine denominator has a logarithmic primitive. With constant denominator the same
-- pair of affine numerators produces a genuine quadratic and hence a cubic primitive.
example : (∫ t in (1 : ℝ)..2, 1 + 2 * t + 3 / (2 + t)) = 4 + 3 * Real.log 4 - 3 * Real.log 3 := by
  have he := integral_affine_reciprocal 1 2 3 2 1 1 2 one_ne_zero (fun x hx => by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    linarith [hx.1])
  norm_num at he ⊢
  linarith

example : (∫ t in (1 : ℝ)..2, 1 + 2 * t + 3 * t ^ 2) = 11 := by
  norm_num [integral_quadratic]

example :
    (6 * 2 / (2 + 4) : ℝ) + 6 * 4 / (2 + 4) = 6 ∧
      (6 * 2 / (2 + 4) : ℝ) / 2 = 1 ∧ (6 * 4 / (2 + 4) : ℝ) / 4 = 1 := by
  simpa only [show (6 / (2 + 4) : ℝ) = 1 by norm_num] using
    split_flow (F := 6) (n₁ := 2) (n₂ := 4) (by norm_num) (by norm_num)

end AncestralHazardsTest
