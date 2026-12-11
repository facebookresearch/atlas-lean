/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Threshold equation for spike initiation

With sodium availability and the other conductances held fixed, the two subthreshold
approximations of Platkiewicz and Brette turn the single-compartment membrane current into
an exponential integrate-and-fire current. The threshold for slow inputs is the voltage at
the minimum of the current–voltage curve, not a prescribed reset or a threshold for pulses.

Source: J. Platkiewicz and R. Brette, *A Threshold Equation for Action Potential Initiation*,
PLoS Computational Biology 6 (2010), e1000850, “The threshold equation” and “Exponential
approximation”, https://doi.org/10.1371/journal.pcbi.1000850.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.SpikeInitiationThreshold

open Set
open scoped BigOperators

/-- Frozen single-compartment parameters. The leak and maximal sodium conductances `gL`, `gNa`
are positive, with reversals `eL`, `eNa`. The activation midpoint `vA` is below `eNa`, the slope
`kA` is positive, and the fraction `h` of available sodium channels lies in `(0, 1]`. The other
channels have conductances `g i ≥ 0` and reversals `e i`; neither leak nor sodium is indexed by `ι`.
Currents below use the inward-positive sign convention. -/
structure Parameters (ι : Type*) where
  gL : ℝ
  eL : ℝ
  gNa : ℝ
  eNa : ℝ
  vA : ℝ
  kA : ℝ
  h : ℝ
  g : ι → ℝ
  e : ι → ℝ
  gL_pos : 0 < gL
  gNa_pos : 0 < gNa
  vA_lt_eNa : vA < eNa
  kA_pos : 0 < kA
  h_mem : h ∈ Ioc 0 1
  g_nonneg : ∀ i, 0 ≤ g i

variable {ι : Type*}

/-- The leak-and-sodium baseline threshold `V_T = V_a − k_a log(g_Na (E_Na − V_a)/(k_a g_L))`,
with natural logarithm and positive argument. -/
noncomputable def baselineThreshold (p : Parameters ι) : ℝ :=
  p.vA - p.kA * Real.log (p.gNa * (p.eNa - p.vA) / (p.kA * p.gL))

variable [Fintype ι]

/-- Total non-sodium conductance `g_tot = g_L + ∑ᵢ gᵢ`, including the leak exactly once. -/
noncomputable def gTot (p : Parameters ι) : ℝ := p.gL + ∑ i, p.g i

/-- The conductance-weighted reversal `E* = (g_L E_L + ∑ᵢ gᵢ Eᵢ) / g_tot` of the
non-sodium channels; the positive leak ensures `g_tot > 0` even for an empty family. -/
noncomputable def effectiveReversal (p : Parameters ι) : ℝ :=
  (p.gL * p.eL + ∑ i, p.g i * p.e i) / gTot p

/-- The threshold `θ = V_T + k_a log(g_tot/g_L) − k_a log h`, where `V_T` is
`baselineThreshold`. Both natural logarithms have positive arguments. -/
noncomputable def spikeThreshold (p : Parameters ι) : ℝ :=
  baselineThreshold p + p.kA * Real.log (gTot p / p.gL) - p.kA * Real.log p.h

/-- The approximated membrane RHS `C dV/dt`, with inward-positive applied current `I`:
`g_L (E_L − V) + ∑ᵢ gᵢ (Eᵢ − V) + g_Na h (E_Na − V_a) exp((V − V_a)/k_a) + I`.
The Boltzmann activation is replaced by its exponential tail and the sodium driving force
`E_Na − V` by `E_Na − V_a`; no equality to the original Boltzmann current is assumed. -/
noncomputable def approxMembraneRHS (p : Parameters ι) (V I : ℝ) : ℝ :=
  p.gL * (p.eL - V) + (∑ i, p.g i * (p.e i - V)) +
    p.gNa * p.h * (p.eNa - p.vA) * Real.exp ((V - p.vA) / p.kA) + I

/-- The exponential integrate-and-fire current without applied input:
`F(V) = g_tot (E* − V) + g_tot k_a exp((V − θ)/k_a)`, at frozen `h` and `gᵢ`. -/
noncomputable def eifCurrentVoltage (p : Parameters ι) (V : ℝ) : ℝ :=
  gTot p * (effectiveReversal p - V) + gTot p * p.kA * Real.exp ((V - spikeThreshold p) / p.kA)

/-- The exponential integrate-and-fire membrane RHS `C dV/dt = F(V) + I`, with `F` the
input-free `eifCurrentVoltage` and `I` the inward-positive applied current. -/
noncomputable def eifMembraneRHS (p : Parameters ι) (V I : ℝ) : ℝ := eifCurrentVoltage p V + I

private theorem gTot_pos (p : Parameters ι) : 0 < gTot p :=
  add_pos_of_pos_of_nonneg p.gL_pos (Finset.sum_nonneg fun i _ => p.g_nonneg i)

private theorem passiveCurrent_eq (p : Parameters ι) (V : ℝ) :
    p.gL * (p.eL - V) + (∑ i, p.g i * (p.e i - V)) = gTot p * (effectiveReversal p - V) := by
  have hw : gTot p * effectiveReversal p = p.gL * p.eL + ∑ i, p.g i * p.e i := by
    unfold effectiveReversal
    field_simp [(gTot_pos p).ne']
  simp_rw [mul_sub]
  rw [hw, Finset.sum_sub_distrib, ← Finset.sum_mul, gTot]
  ring

private theorem sodiumCurrent_eq (p : Parameters ι) (V : ℝ) :
    p.gNa * p.h * (p.eNa - p.vA) * Real.exp ((V - p.vA) / p.kA) =
      gTot p * p.kA * Real.exp ((V - spikeThreshold p) / p.kA) := by
  let a := p.gNa * (p.eNa - p.vA) / (p.kA * p.gL)
  let b := gTot p / p.gL
  have ha : 0 < a := div_pos (mul_pos p.gNa_pos (sub_pos.mpr p.vA_lt_eNa))
    (mul_pos p.kA_pos p.gL_pos)
  have hb : 0 < b := div_pos (gTot_pos p) p.gL_pos
  have harg : (V - spikeThreshold p) / p.kA =
      (V - p.vA) / p.kA + Real.log a - Real.log b + Real.log p.h := by
    change (V - (p.vA - p.kA * Real.log a + p.kA * Real.log b - p.kA * Real.log p.h)) / p.kA = _
    field_simp [p.kA_pos.ne'] <;> ring
  rw [harg, Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_log ha, Real.exp_log hb,
    Real.exp_log p.h_mem.1]
  dsimp [a, b]
  field_simp [p.gL_pos.ne', p.kA_pos.ne', (gTot_pos p).ne'] <;> ring

private theorem current_hasDerivAt (p : Parameters ι) (V : ℝ) :
    HasDerivAt (eifCurrentVoltage p)
      (gTot p * (Real.exp ((V - spikeThreshold p) / p.kA) - 1)) V := by
  have hid := hasDerivAt_id' V
  have hpass := (hid.const_sub (effectiveReversal p)).const_mul (gTot p)
  have hexp := (((hid.sub_const (spikeThreshold p)).div_const p.kA).exp).const_mul (gTot p * p.kA)
  apply (hpass.add hexp).congr_deriv
  field_simp [p.kA_pos.ne'] <;> ring

/-- **Threshold equation for spike initiation** (Platkiewicz and Brette, 2010, “Exponential
approximation”). Freeze `0 < h ≤ 1` and the finite family `gᵢ ≥ 0`, with `g_L, g_Na, k_a > 0`
and `E_Na > V_a`. After the activation and driving-force replacements in `approxMembraneRHS`,
its RHS equals `F(V) + I` for all voltages and currents, with `θ = spikeThreshold p`.
The derivative `F′(V) = g_tot (exp((V − θ)/k_a) − 1)` vanishes exactly at `θ`.
Derived here: `F` is strictly decreasing up to `θ`, strictly increasing thereafter, and larger
at every other voltage; a constant current gives a strictly positive RHS at every voltage
exactly when `I > −F(θ)`. With full availability and no other conductance, `θ = V_T`. -/
theorem thresholdEquationForSpikeInitiation (p : Parameters ι) :
    let θ := spikeThreshold p
    let F := eifCurrentVoltage p
    (∀ V I, approxMembraneRHS p V I = eifMembraneRHS p V I) ∧
      (∀ V, HasDerivAt F (gTot p * (Real.exp ((V - θ) / p.kA) - 1)) V) ∧
      (∀ V, deriv F V = 0 ↔ V = θ) ∧ StrictAntiOn F (Iic θ) ∧ StrictMonoOn F (Ici θ) ∧
      (∀ V, V ≠ θ → F θ < F V) ∧ (∀ I, (∀ V, 0 < eifMembraneRHS p V I) ↔ -F θ < I) ∧
      (p.h = 1 → (∀ i, p.g i = 0) → θ = baselineThreshold p) := by
  let θ := spikeThreshold p
  let F := eifCurrentVoltage p
  have hc : Continuous F :=
    continuous_iff_continuousAt.mpr fun V => (current_hasDerivAt p V).continuousAt
  have hleft : StrictAntiOn F (Iic θ) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic _) hc.continuousOn
    intro V hV
    rw [interior_Iic, mem_Iio] at hV
    rw [(current_hasDerivAt p V).deriv]
    exact mul_neg_of_pos_of_neg (gTot_pos p)
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hV) p.kA_pos)))
  have hright : StrictMonoOn F (Ici θ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
    intro V hV
    rw [interior_Ici, mem_Ioi] at hV
    rw [(current_hasDerivAt p V).deriv]
    exact mul_pos (gTot_pos p)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (sub_pos.mpr hV) p.kA_pos)))
  have hmin (V : ℝ) (hV : V ≠ θ) : F θ < F V := by
    rcases lt_or_gt_of_ne hV with h | h
    · exact hleft h.le le_rfl h
    · exact hright le_rfl h.le h
  refine ⟨?_, current_hasDerivAt p, ?_, hleft, hright, hmin, ?_, ?_⟩
  · intro V I
    unfold approxMembraneRHS eifMembraneRHS eifCurrentVoltage
    rw [passiveCurrent_eq, sodiumCurrent_eq]
  · intro V
    rw [(current_hasDerivAt p V).deriv]
    simp [mul_eq_zero, (gTot_pos p).ne', sub_eq_zero, Real.exp_eq_one_iff, div_eq_zero_iff,
      p.kA_pos.ne']
  · intro I
    constructor
    · intro h
      have hθ : 0 < F θ + I := h θ
      linarith
    · intro h V
      change 0 < F V + I
      rcases eq_or_ne V θ with rfl | hV
      · linarith
      · linarith [hmin V hV]
  · intro hh hg
    simp [spikeThreshold, gTot, hh, hg, p.gL_pos.ne']

end Domains.Biology.Neuroscience.SpikeInitiationThreshold
