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

public section

open Domains.Biology.PopulationGenetics.Coalescent.AncestralHazards
open ProbabilityTheory.IntegratedHazardClock MeasureTheory Set Filter
open scoped ENNReal Topology

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.AncestralHazards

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
example :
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


private theorem rate_const (e : Channel Bool) (t : ℝ) :
    eventRate sizes fractions counts e t = eventRate sizes fractions counts e 3 := by
  rcases e with i | ⟨⟨i, j⟩, _⟩ <;> rfl

private theorem rates_int (a b : ℝ) (e : Channel Bool) :
    IntervalIntegrable (eventRate sizes fractions counts e) volume a b := by
  rw [funext (rate_const e)]
  exact intervalIntegrable_const

-- The mass for the backward channel false → true is the forward true → false rate times
-- the donor/recipient size ratio and three lineages, accumulated over only the requested epoch.
private theorem ab_mass : epochIntensity (eventRate sizes fractions counts ab) 3 5 univ =
    ENNReal.ofReal (15 / 7) := by
  have he : eventRate sizes fractions counts ab = fun _ => 15 / 14 := by
    funext t; norm_num [eventRate, backwardRate, sizes, fractions, counts, ab]
  rw [he]
  norm_num [epochIntensity, withDensity_apply, Real.volume_Ioc]
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

example : epochLaw sizes fractions counts 3 5 (rates_int 3 5) {η | ∀ e, η e univ = 0} =
    ENNReal.ofReal (Real.exp (-(638 / 105))) := by
  have hν : ∀ i t, (3 : ℝ) ≤ t → 0 < sizes i t := fun i _ _ => by cases i <;> norm_num [sizes]
  have hm : ∀ i j t, (3 : ℝ) ≤ t → 0 ≤ fractions i j t := fun i j _ _ => by
    cases i <;> cases j <;> norm_num [fractions]
  have hi := fun e s (_ : (3 : ℝ) ≤ s) => rates_int 3 s e
  rw [epochLaw_zero_eq_race _ _ _ (by norm_num) hν hm hi,
    volume_nextWait_gt (fun e s hs => eventRate_nonneg (fun i => hν i s hs)
      (fun i j => hm i j s hs) counts e) hi (by norm_num)]
  have H (e : Channel Bool) : (∫ s in (3 : ℝ)..5, eventRate sizes fractions counts e s) =
      2 * eventRate sizes fractions counts e 3 := by
    rw [funext (rate_const e), intervalIntegral.integral_const]; norm_num
  simp_rw [H]
  rw [show (Finset.univ : Finset (Channel Bool)) = {.inl false, .inl true, ab, ba} by
    decide +kernel]
  norm_num [eventRate, backwardRate, sizes, fractions, counts, ab, ba, Nat.choose]

-- Here the cut sets differ by channel: requests for the empty set have mean zero.
example : (epochLaw sizes fractions counts 3 5 (rates_int 3 5)).map
    (fun η e => η e (if e = ab then univ else ∅)) = Measure.pi fun e =>
      (ProbabilityTheory.poissonMeasure (if e = ab then 15 / 7 else 0)).map
        (Nat.cast : ℕ → ℝ≥0∞) := by
  classical
  rw [epochLaw_counts _ _ _ _ _ _ _ (fun e => by split <;> measurability)]
  congr 1
  funext e
  by_cases he : e = ab
  · subst e
    simp only [ite_true, ab_mass]
    congr 2
    apply NNReal.eq
    norm_num [ENNReal.coe_toNNReal_eq_toReal]
  · simp [he]

-- Equation (5): (1+2t)(3+t)/(2+t) = 3+2t-3/(2+t); the other directional fraction is zero.
private def affineSizes (i : Bool) (t : ℝ) := if i then 3 + t else 2 + t
private def affineFrac (i j : Bool) (t : ℝ) := if i && !j then 1 + 2*t else 0

example : backwardRate affineSizes affineFrac false true 1 = 4 := by
  have h := backwardRate_affine affineSizes affineFrac false true 1 2 3 1 2 1 one_ne_zero 1
  norm_num [affineSizes, affineFrac] at h
  exact h

example : (∫ x in (1 : ℝ)..2, backwardRate affineSizes affineFrac false true x) =
    6 - 3 * Real.log 4 + 3 * Real.log 3 := by
  have h := integral_backwardRate_affine affineSizes affineFrac false true 1 2 3 1 2 1 1 2
    one_ne_zero (fun _ _ => by simp [affineFrac]) (fun _ _ => by simp [affineSizes])
    (fun _ _ => by simp [affineSizes]) (fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1])
  norm_num at h ⊢
  linarith

-- Constant receiving size two gives the quadratic rate (1+2x)(3+x)/2; not an affine rate.
example :
    let ν := fun (i : Bool) (x : ℝ) => if i then 3+x else 2
    (∫ x in (1 : ℝ)..2, backwardRate ν affineFrac false true x) = 109 / 12 := by
  intro ν
  have h := integral_backwardRate_const_size ν affineFrac false true 1 2 3 1 2 1 2 (by norm_num)
    (fun _ _ => by simp [affineFrac]) (fun _ _ => by simp [ν]) (fun _ _ => by simp [ν])
  norm_num at h ⊢
  exact h

-- Scale all ages and sizes, not just the denominator. The directed rate is halved.
example : eventRate (fun i (s : ℝ) => 2 * sizes i (s / 2))
    (fun i j (s : ℝ) => fractions i j (s / 2) / 2) counts ab 6 = 15 / 28 := by
  have h := eventRate_rescale sizes fractions counts ab (c := 2) (by norm_num) 3
  norm_num [eventRate, backwardRate, sizes, fractions, counts, ab] at h ⊢

-- Unequal sizes in the split example: input fractions from a are 1, 1/3 and 2/3;
-- flows are 6, 2 and 4, yet all three reverse per-lineage rates toward a are one.
example :
    let ν := fun (i : Fin 4) (_ : ℝ) => if i = 2 then (2 : ℝ) else if i = 3 then 4 else 6
    let m := fun (i j : Fin 4) (_ : ℝ) => if i ≠ 0 then (0 : ℝ) else
      if j = 1 then 1 else if j = 2 then 1/3 else if j = 3 then 2/3 else 0
    m 0 2 3 * ν 0 3 + m 0 3 3 * ν 0 3 = 6 ∧ backwardRate ν m 2 0 3 = 1 ∧
      backwardRate ν m 3 0 3 = 1 := by
  intro ν m
  have h := backwardRate_proportional_split ν m 0 1 2 3 3 (by norm_num [ν]) (by norm_num [ν])
    (by norm_num [ν]) (by norm_num [m, ν]) (by norm_num [m, ν])
  have hp : backwardRate ν m 1 0 3 = 1 := by norm_num [backwardRate, ν, m]
  exact ⟨by rw [← add_mul, h.1]; norm_num [m, ν], h.2.1.trans hp, h.2.2.trans hp⟩

-- Compare the *law* and density of two different clocks in the same asymmetric history.
example :
    let oneLine := fun _ : Bool => 1
    volume {u | ENNReal.ofReal 2 < wait (eventRate sizes fractions oneLine ab) 3 u} =
      ENNReal.ofReal (Real.exp (-(5/7))) ∧
    eventDensity (eventRate sizes fractions oneLine ab) 3 5 = (5/14) * Real.exp (-(5/7)) := by
  intro oneLine
  have he : backwardRate sizes fractions false true = fun _ => 5 / 14 := by
    funext x; norm_num [backwardRate, sizes, fractions]
  have h := lineage_migration_law sizes fractions oneLine false true (by decide) rfl
    (τ := 3) (t := 5) (by norm_num) (fun i x _ => by cases i <;> norm_num [sizes])
    (fun _ _ => by norm_num [fractions]) (fun _ _ => by rw [he]; exact intervalIntegrable_const)
  norm_num [he, ab] at h ⊢
  exact h

example :
    volume {u | ENNReal.ofReal 2 < wait (eventRate sizes fractions counts (.inl true)) 3 u} =
      ENNReal.ofReal (Real.exp (-(2/5))) ∧
    eventDensity (eventRate sizes fractions counts (.inl true)) 3 5 =
      (1/5) * Real.exp (-(2/5)) := by
  have h := pair_coalescence_law sizes fractions counts true rfl (τ := 3) (t := 5)
    (by norm_num) (fun _ _ => by norm_num [sizes]) (fun _ _ => by
      simp only [sizes, ↓reduceIte]; exact intervalIntegrable_const)
  norm_num [sizes] at h ⊢
  exact h

/-- With zero receiving size, totalized real division returns zero for every forward history. -/
public theorem zero_receiving_size (m : Bool → Bool → ℝ → ℝ) (t : ℝ) :
    backwardRate (fun i _ => if i then 5 else 0) m false true t = 0 := by
  simp [backwardRate]

end DomainsTest.Biology.PopulationGenetics.Coalescent.AncestralHazards
