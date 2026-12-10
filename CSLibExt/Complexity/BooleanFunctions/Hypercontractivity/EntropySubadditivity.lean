/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.Hypercontractivity.PBiasedEntropy

@[expose] public section

/-!
# Entropy subadditivity and the damping-hard route

Damped-mass estimates, the log-balance threshold, and the fact that positive variance
forces positive max influence. `esa_DampingHard q` is a uniform damping estimate over
`p ∈ (1/2, q)`; it implies the damping witness, rho-optimisation, KKL hypercontractivity
and p-biased hypercontractivity. Status: the predicate is not proved for any `q > 1/2`;
`esa_dampingHard_c0` is the corresponding pointwise base estimate.

## Main definitions

* `esa_DampingHard`: the uniform damping estimate over a window `(1/2, q)`.

## Main results

* `esa_dampedMass_le`: damped Fourier mass is bounded by max influence.
* `esa_dampingWitness_of_hard`, `esa_rhoOptimise_of_hard`, `esa_kklHC_of_hard`,
  `esa_PBiasedHC_of_hard`: the conditional chain from the damping-hard predicate.
-/

open scoped BigOperators
open Finset
open Real

set_option linter.style.longLine false

namespace StatMech.Probability

open StatMech StatMech.OSSS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem esa_dampedMass_le {p r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (f : ConfigSpace ι → ℝ) :
    pen_dampedMass p r f
      ≤ r * (∑ S ∈ (univ.erase (∅ : Finset ι)), (ptn_coeff p f S) ^ 2) := by
  unfold pen_dampedMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  have hScard : 1 ≤ S.card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
  have hrpow : r ^ S.card ≤ r := by
    calc r ^ S.card ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1 hScard
      _ = r := pow_one r
  nlinarith [sq_nonneg (ptn_coeff p f S), hrpow, hr0.le]

theorem esa_logBalance_threshold {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < Real.exp (-(1 / (2 * (p * (1 - p))))) ∧
    Real.exp (-(1 / (2 * (p * (1 - p))))) < 1 ∧
    4 * (p * (1 - p)) * Real.log (1 / Real.exp (-(1 / (2 * (p * (1 - p)))))) = 2 := by
  have hσ2pos : 0 < p * (1 - p) := by nlinarith
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · rw [Real.exp_lt_one_iff]
    have : 0 < 1 / (2 * (p * (1 - p))) := by positivity
    linarith
  · rw [one_div, Real.log_inv, Real.log_exp, neg_neg, one_div]
    have hne : (2 : ℝ) * (p * (1 - p)) ≠ 0 := by positivity
    rw [show (4 : ℝ) * (p * (1 - p)) = 2 * (2 * (p * (1 - p))) from by ring]
    rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]

theorem esa_maxInfl_pos_of_var_pos {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {ν : E → Bool → ℝ} (hν : OSSS.IsProbWeight ν) (φ : ConfigSpace E → Bool)
    (hVar : 0 < OSSS.var ν (fun ω => if φ ω then (1 : ℝ) else 0)) :
    0 < maxInfl ν (fun ω => if φ ω then (1 : ℝ) else 0) := by
  set f := fun ω => if φ ω then (1 : ℝ) else 0 with hf
  have hVT : OSSS.var ν f ≤ totalInfl ν f := OSSS.Poincare.poincare hν φ
  have hTm : totalInfl ν f ≤ (Fintype.card E : ℝ) * maxInfl ν f := kkl_maxInfl_ge_avg ν f
  have hcard : (0 : ℝ) < (Fintype.card E : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hmnn : 0 ≤ maxInfl ν f := kkl_maxInfl_nonneg hν f
  by_contra hle
  rw [not_lt] at hle
  have : maxInfl ν f = 0 := le_antisymm hle hmnn
  rw [this, mul_zero] at hTm
  linarith [hVT, hTm, hVar]

/-- The uniform damping estimate over a window `(1/2, q)`: for every `p` in the window
and every Boolean function with positive variance and positive max influence, the damped
mass is controlled. Not proved for any `q > 1/2`. -/
def esa_DampingHard (q : ℝ) : Prop :=
  ∀ p ∈ Set.Ioo (1 / 2 : ℝ) q, p < 1 → ∀ {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (φ : ConfigSpace E → Bool),
    0 < OSSS.var (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) →
      0 < maxInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) →
      maxInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)
        < Real.exp (-(1 / (2 * (p * (1 - p))))) →
        ∃ r : ℝ, 0 < r ∧ r < 1 ∧
          pen_dampedMass p r (fun ω => if φ ω then (1 : ℝ) else 0)
            ≤ maxInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)
              * OSSS.var (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)
          ∧ 4 * (p * (1 - p)) * Real.log (1 / r) ≤ 2

/-- For `f : ConfigSpace ι → ℝ` on a finite index type `ι` with decidable equality, if
`0 < p < 1` and the log-balance threshold `exp (-(1 / (2 p (1 - p))))` is at most `δ`, then
there is a radius `r ∈ (0, 1)` with `pen_dampedMass p r f ≤ δ * var f` (variance under the
`p`-biased weights) and `4 p (1 - p) log (1 / r) ≤ 2`.

The proof takes the threshold `exp (-(1 / (2 p (1 - p))))` itself as the witness `r`. -/
private lemma esa_dampedMass_at_threshold {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : ConfigSpace ι → ℝ) (hδ : Real.exp (-(1 / (2 * (p * (1 - p))))) ≤ δ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      pen_dampedMass p r f ≤ δ * OSSS.var (OSSS.bernoulliWeight p) f
      ∧ 4 * (p * (1 - p)) * Real.log (1 / r) ≤ 2 := by
  obtain ⟨hr0pos, hr0lt1, hr0bal⟩ := esa_logBalance_threshold hp0 hp1
  have hVF := ptn_var_eq_fourierWeight hp0 hp1 f
  have hVnn : 0 ≤ OSSS.var (OSSS.bernoulliWeight p) f :=
    kkl_var_nonneg (OSSS.bernoulliWeight_isProbWeight (E := ι) hp0.le hp1.le) f
  refine ⟨Real.exp (-(1 / (2 * (p * (1 - p))))), hr0pos, hr0lt1, ?_, le_of_eq hr0bal⟩
  calc pen_dampedMass p (Real.exp (-(1 / (2 * (p * (1 - p)))))) f
      ≤ Real.exp (-(1 / (2 * (p * (1 - p))))) * OSSS.var (OSSS.bernoulliWeight p) f := by
        rw [hVF]; exact esa_dampedMass_le hr0pos hr0lt1.le f
    _ ≤ δ * OSSS.var (OSSS.bernoulliWeight p) f := mul_le_mul_of_nonneg_right hδ hVnn

theorem esa_dampingWitness_of_hard {q : ℝ} (H : esa_DampingHard q) : pen_DampingWitness q := by
  intro p hp hp1 E _ _ _ φ hVar
  have hp0 : 0 < p := by have := hp.1; linarith
  set f := fun ω => if φ ω then (1 : ℝ) else 0
  set δ := maxInfl (OSSS.bernoulliWeight p) f
  have hδpos : 0 < δ :=
    esa_maxInfl_pos_of_var_pos (bernoulliWeight_isProbWeight hp0.le hp1.le) φ hVar
  rcases le_or_gt (Real.exp (-(1 / (2 * (p * (1 - p)))))) δ with hcase | hcase
  · exact esa_dampedMass_at_threshold hp0 hp1 f hcase
  · exact H p hp hp1 φ hVar hδpos hcase

theorem esa_rhoOptimise_of_hard {q : ℝ} (H : esa_DampingHard q) : ptn_RhoOptimise q :=
  pen_rhoOptimise_of_damping (esa_dampingWitness_of_hard H)

theorem esa_kklHC_of_hard {q : ℝ} (H : esa_DampingHard q)
    {p : ℝ} (hp : p ∈ Set.Ioo (1 / 2 : ℝ) q) (hp1 : p < 1) :
    KKLHypercontractive p 2 :=
  pen_kklHC_of_damping (esa_dampingWitness_of_hard H) hp hp1

theorem esa_PBiasedHC_of_hard {q : ℝ} (hq : q ≤ 1) (H : esa_DampingHard q) :
    kpb_PBiasedHC q :=
  pen_PBiasedHC_of_damping hq (esa_dampingWitness_of_hard H)

theorem esa_dampingHard_c0 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (φ : ConfigSpace E → Bool) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      pen_dampedMass p r (fun ω => if φ ω then (1 : ℝ) else 0)
        ≤ (1 : ℝ) * OSSS.var (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)
      ∧ 4 * (p * (1 - p)) * Real.log (1 / r) ≤ 2 :=
  esa_dampedMass_at_threshold hp0 hp1 (fun ω => if φ ω then (1 : ℝ) else 0)
    (esa_logBalance_threshold hp0 hp1).2.1.le

end StatMech.Probability
