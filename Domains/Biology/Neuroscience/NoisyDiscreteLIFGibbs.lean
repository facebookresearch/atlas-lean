/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Prod
import MathlibExt.Probability.Distributions.GaussianTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Conditioning on an observed silent step of a noisy leaky neuron

A spike resets the potential, but not conditioning on the subsequent silence. This distinction
already affects the firing probability of one neuron two steps after reset.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Neuroscience.NoisyDiscreteLIF

/-- One step for one neuron with threshold `θ`, leak `γ`, self-weight `w`, constant input `i`,
noise scale `σ`, current potential `v`, and noise realization `z`. The next potential is
`w + i + σ z` if `θ ≤ v` and `γ v + i + σ z` otherwise. The expression is defined on all real
arguments; the stochastic model uses `0 < θ`, `0 ≤ γ < 1`, `0 < σ` and independent standard
normal draws for `z`.
Sources: B. Cessac, J. Math. Biol. 62 (2011), 863–900, §2.1, equation (1),
https://doi.org/10.1007/s00285-010-0358-4. -/
noncomputable def oneNeuronStep (θ γ w i σ v z : ℝ) : ℝ :=
  (if θ ≤ v then w else γ * v) + i + σ * z

private noncomputable abbrev G : Measure ℝ := gaussianReal 0 1

private noncomputable abbrev P : Measure (ℝ × ℝ) := G.prod G

private lemma openMassPos {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) : 0 < G.real U := by
  let : Measure.IsOpenPosMeasure G :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  exact ENNReal.toReal_pos (hU.measure_ne_zero G hne) (measure_ne_top _ _)

private lemma positiveHalfMass : G.real (Ioi 0) = 1 / 2 := by
  rw [Measure.real, gaussianReal_Ioi_zero (v := 1) one_ne_zero]
  norm_num

private lemma wedge_lt :
    P.real {p : ℝ × ℝ | p.1 < 0 ∧ 0 ≤ p.1 / 2 + p.2} < G.real (Iio 0) * (1 / 2) := by
  let A := {p : ℝ × ℝ | p.1 < 0 ∧ 0 ≤ p.1 / 2 + p.2}
  let B := Ioo (-2 : ℝ) (-1) ×ˢ Ioo (0 : ℝ) (1 / 2)
  have hB : 0 < P.real B := by
    change 0 < P.real (Ioo (-2 : ℝ) (-1) ×ˢ Ioo (0 : ℝ) (1 / 2))
    rw [measureReal_prod_prod]
    exact mul_pos (openMassPos isOpen_Ioo (nonempty_Ioo.mpr (by norm_num)))
      (openMassPos isOpen_Ioo (nonempty_Ioo.mpr (by norm_num)))
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    intro p ha hb
    change p.1 < 0 ∧ 0 ≤ p.1 / 2 + p.2 at ha
    change (-2 < p.1 ∧ p.1 < -1) ∧ 0 < p.2 ∧ p.2 < 1 / 2 at hb
    linarith [ha.2, hb.1.2, hb.2.2]
  have hsub : A ∪ B ⊆ Iio (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    intro p hp
    rcases hp with ha | hb
    · change p.1 < 0 ∧ 0 ≤ p.1 / 2 + p.2 at ha
      exact ⟨ha.1, by change 0 < p.2; linarith [ha.1, ha.2]⟩
    · change (-2 < p.1 ∧ p.1 < -1) ∧ 0 < p.2 ∧ p.2 < 1 / 2 at hb
      exact ⟨by change p.1 < 0; linarith [hb.1.2], hb.2.1⟩
  have hle := measureReal_mono (μ := P) hsub
  rw [measureReal_union hdis (measurableSet_Ioo.prod measurableSet_Ioo),
    measureReal_prod_prod (Iio (0 : ℝ)) (Ioi (0 : ℝ)), positiveHalfMass] at hle
  change P.real A < _
  linarith

/-- A neuron starts at threshold `1`, with leak, self-weight, and constant input all `1/2`,
noise scale `1`, and two independent standard normal innovations. Given silence at time one,
the probability of firing at time two is strictly less than `1/2`. The first innovation must
be negative on the conditioning event. This is a counterexample to identifying the conditional
firing probability for the voltage recursion with the Gaussian upper tail in equation (19):
on this raster equations (5)–(6) give `C = 1`, the threshold itself.
Sources: B. Cessac, J. Math. Biol. 62 (2011), 863–900, §2, equations (1), (5)–(8), (19),
https://doi.org/10.1007/s00285-010-0358-4. The strict inequality is derived here. -/
theorem firingProb_afterSpikeAndSilence_lt_half :
    let step := oneNeuronStep 1 (1 / 2) (1 / 2) (1 / 2) 1
    let silent := {p : ℝ × ℝ | step 1 p.1 < 1}
    let fires := {p : ℝ × ℝ | 1 ≤ step (step 1 p.1) p.2}
    let ν := gaussianReal 0 1
    (ProbabilityTheory.cond (ν.prod ν) silent).real fires < 1 / 2 := by
  let step := oneNeuronStep 1 (1 / 2) (1 / 2) (1 / 2) 1
  let S := {p : ℝ × ℝ | step 1 p.1 < 1}
  let F := {p : ℝ × ℝ | 1 ≤ step (step 1 p.1) p.2}
  change (ProbabilityTheory.cond P S).real F < 1 / 2
  have hreset (x : ℝ) : step 1 x = 1 + x := by norm_num [step, oneNeuronStep]
  have hs : S = Iio (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext p
    change (step 1 p.1 < 1) ↔ p.1 < 0 ∧ p.2 ∈ (univ : Set ℝ)
    simp only [hreset, mem_univ, and_true]
    constructor <;> intro h <;> linarith
  have hsf : S ∩ F = {p : ℝ × ℝ | p.1 < 0 ∧ 0 ≤ p.1 / 2 + p.2} := by
    ext p
    change (step 1 p.1 < 1 ∧ 1 ≤ step (step 1 p.1) p.2) ↔ _
    simp only [hreset, mem_ofPred_eq]
    by_cases h : 1 ≤ 1 + p.1
    · have hx : ¬p.1 < 0 := by linarith
      simp [not_lt.mpr h, hx]
    · have hx : 1 + p.1 < 1 := lt_of_not_ge h
      have hx' : p.1 < 0 := by linarith
      simp only [hx, hx', true_and, step, oneNeuronStep, ite_eq_right h, one_mul]
      constructor <;> intro h' <;> linarith
  have hms : MeasurableSet S := hs ▸ measurableSet_Iio.prod MeasurableSet.univ
  have hmass : P.real S = G.real (Iio 0) := by rw [hs, measureReal_prod_prod]; simp
  have hpos := openMassPos (U := Iio 0) isOpen_Iio nonempty_Iio
  rw [Measure.real, cond_apply hms, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (P.real S)⁻¹ * P.real (S ∩ F) < 1 / 2
  rw [hmass, hsf, ← div_eq_inv_mul, div_lt_iff₀ hpos, mul_comm (1 / 2 : ℝ)]
  exact wedge_lt

end Neuroscience.NoisyDiscreteLIF
