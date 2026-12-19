/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Topology.DiscreteSubset

/-! # Insulin secretion in the threshold-and-packet model

The insulin secretion of a population of secretory units, given as two sums of Dirac masses:
one at each firing time of each unit, weighted by the positive part of the packet the unit held,
and one weighted by its negative part. -/

@[expose] public section

namespace WantedExt.Biology.ThresholdAndPacketWanted

open Filter MeasureTheory Topology

/-- **Insulin secretion in the threshold-and-packet model.** Given an admissible
trajectory of a finite population of secretory units, construct its insulin secretion impulse
measures. The hypotheses state the model directly: a shared continuous positive glycemia input
on `[-τ, ∞)`, the parameter restrictions, isolated threshold hits, the three between-firing
ODEs, and the refractory threshold and empty packet after each hit. The conclusion specifies
secretion on every measurable set as the sum of the released pre-firing packets.

At a positive firing time, threshold and packet values equal their left limits; at zero they
are the initial pre-firing state. Right limits specify the resets. Potentiation is continuous
through firings. Initial values are unrestricted. The two measures retain the positive and
negative parts of real packet weights separately, allowing infinite masses without taking
an undefined difference. Neither local finiteness nor finite total secretion is required.
The supplied trajectories satisfy the model; no existence, uniqueness, or stability of
trajectories is asserted.

Source: A. De Gaetano, C. Gaz, P. Palumbo and S. Panunzi, "A Unifying Organ Model of Pancreatic
Insulin Secretion", PLOS ONE 10(11) (2015), e0142344,
https://doi.org/10.1371/journal.pone.0142344, Materials and Methods, "Modelling the pancreas",
Eqs. (1)–(4), the impulse notation, Eq. (3) for potentiation and Remark 1 for the basal packet. -/
noncomputable def threshold_and_packet_secretion (N : ℕ)
    (restingThreshold refractoryThreshold recoveryRate refillRate decayRate
      potentiationRate halfMaxGlycemia exponent basalPacket : Fin N → ℝ)
    (h_refractory : ∀ n, restingThreshold n < refractoryThreshold n)
    (h_recovery : ∀ n, 0 < recoveryRate n)
    (h_refill : ∀ n, 0 < refillRate n)
    (h_decay : ∀ n, 0 < decayRate n)
    (h_potentiation : ∀ n, 0 < potentiationRate n)
    (h_halfMax : ∀ n, 0 < halfMaxGlycemia n)
    (h_exponent : ∀ n, 0 < exponent n)
    (h_basal : ∀ n, 0 ≤ basalPacket n)
    (τ : ℝ) (hτ : 0 ≤ τ) (G : ℝ → ℝ)
    (hG_continuous : ContinuousOn G (Set.Ici (-τ)))
    (hG_positive : ∀ t ∈ Set.Ici (-τ), 0 < G t)
    (B J D : Fin N → ℝ → ℝ)
    (h_discrete : ∀ n, IsDiscrete {t : ℝ | 0 ≤ t ∧ B n t ≤ G t})
    (h_D_continuous : ∀ n, ContinuousOn (D n) (Set.Ici 0))
    (h_B_before : ∀ n t, 0 ≤ t ∧ B n t ≤ G t → 0 < t →
      Tendsto (B n) (𝓝[Set.Iio t] t) (𝓝 (B n t)))
    (h_J_before : ∀ n t, 0 ≤ t ∧ B n t ≤ G t → 0 < t →
      Tendsto (J n) (𝓝[Set.Iio t] t) (𝓝 (J n t)))
    (h_B_ode : ∀ n t, 0 ≤ t → ¬ (0 ≤ t ∧ B n t ≤ G t) →
      HasDerivWithinAt (B n) (-recoveryRate n * (B n t - restingThreshold n))
        (Set.Ici 0) t)
    (h_J_ode : ∀ n t, 0 ≤ t → ¬ (0 ≤ t ∧ B n t ≤ G t) →
      HasDerivWithinAt (J n) (refillRate n * (D n t - J n t)) (Set.Ici 0) t)
    (h_D_ode : ∀ n t, 0 ≤ t → ¬ (0 ≤ t ∧ B n t ≤ G t) →
      HasDerivWithinAt (D n)
        (-decayRate n * (D n t - basalPacket n) +
          potentiationRate n *
            (Real.rpow (G (t - τ)) (exponent n) /
              (Real.rpow (G (t - τ)) (exponent n) +
                Real.rpow (halfMaxGlycemia n) (exponent n)))) (Set.Ici 0) t)
    (h_B_reset : ∀ n t, 0 ≤ t ∧ B n t ≤ G t →
      Tendsto (B n) (𝓝[Set.Ioi t] t) (𝓝 (refractoryThreshold n)))
    (h_J_reset : ∀ n t, 0 ≤ t ∧ B n t ≤ G t →
      Tendsto (J n) (𝓝[Set.Ioi t] t) (𝓝 0)) :
    { ISR : Measure ℝ × Measure ℝ //
      ∀ s : Set ℝ, MeasurableSet s →
        (ISR.1 s = ∑' n : Fin N, ∑' t : {t : ℝ // 0 ≤ t ∧ B n t ≤ G t},
          s.indicator (fun t : ℝ => ENNReal.ofReal (J n t)) (t : ℝ)) ∧
        (ISR.2 s = ∑' n : Fin N, ∑' t : {t : ℝ // 0 ≤ t ∧ B n t ≤ G t},
          s.indicator (fun t : ℝ => ENNReal.ofReal (-J n t)) (t : ℝ)) } :=
  ⟨(Measure.sum fun n : Fin N => Measure.sum fun t : {t : ℝ // 0 ≤ t ∧ B n t ≤ G t} =>
      ENNReal.ofReal (J n t) • Measure.dirac (t : ℝ),
    Measure.sum fun n : Fin N => Measure.sum fun t : {t : ℝ // 0 ≤ t ∧ B n t ≤ G t} =>
      ENNReal.ofReal (-J n t) • Measure.dirac (t : ℝ)),
    fun s hs => by
      simp only [Measure.sum_apply _ hs, smul_apply, Measure.dirac_apply' _ hs,
        smul_eq_mul]
      refine ⟨?_, ?_⟩ <;>
      · refine tsum_congr fun n => tsum_congr fun t => ?_
        by_cases ht : (t : ℝ) ∈ s <;> simp [ht]⟩

end WantedExt.Biology.ThresholdAndPacketWanted
