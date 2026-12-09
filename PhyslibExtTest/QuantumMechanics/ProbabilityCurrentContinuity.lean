/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumMechanics.ProbabilityCurrentContinuity

import Mathlib.Tactic.Linarith

/-!
# Tests for probability current continuity

The corollary below applies `WantedExt.Physics.probability_current_continuity` with positive
mass and reduced Planck constant and nonzero charge. Increasing density forces a negative
coordinate contribution to the divergence; decreasing density forces a positive contribution.
Both conclusions of
`MathlibExtTest.Physics.ProbabilityCurrentContinuity.density_increase_and_decrease` require a
strictly nonzero density derivative.

## References

R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, §§21-1–21-3, equations (21.3), (21.7), (21.11)–(21.12);
§21-2: "Equation (21.11) shows that the probability is conserved locally."
-/

public section

open scoped BigOperators
open WantedExt.Physics.ProbabilityCurrentContinuity

namespace MathlibExtTest.Physics.ProbabilityCurrentContinuity

private theorem density_increase_and_decrease
    (φ : ℝ × (Fin 3 → ℝ) → ℝ) (A : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ψ : ℝ × (Fin 3 → ℝ) → ℂ)
    (hφ : Continuous φ) (hA : Continuous A)
    (hASpace : ∀ j p,
      HasLineDerivAt ℝ (fun x => A (p.1, x)) (spatialPartial A j p) p.2 (Pi.single j 1))
    (hASpaceCont : ∀ j, Continuous (spatialPartial A j))
    (hψTime : ∀ p, HasDerivAt (fun t => ψ (t, p.2)) (timePartial ψ p) p.1)
    (hψTimeCont : Continuous (timePartial ψ))
    (hψSpace : ∀ j p,
      HasLineDerivAt ℝ (fun x => ψ (p.1, x)) (spatialPartial ψ j p) p.2 (Pi.single j 1))
    (hψSpaceCont : ∀ j, Continuous (spatialPartial ψ j))
    (hψSpaceSpace : ∀ j k p,
      HasLineDerivAt ℝ (fun x => spatialPartial ψ k (p.1, x))
        (spatialPartial (spatialPartial ψ k) j p) p.2 (Pi.single j 1))
    (hψSpaceSpaceCont : ∀ j k, Continuous (spatialPartial (spatialPartial ψ k) j))
    (hSchrodinger : ∀ p, Complex.I * (3 : ℂ) * timePartial ψ p =
      kineticOperator 3 1 A ψ p / (4 : ℂ) + (φ p : ℂ) * ψ p)
    (p : ℝ × (Fin 3 → ℝ)) :
    (0 < timePartial (density ψ) p →
      ∃ j, spatialPartial (fun r => current 2 3 1 A ψ r j) j p < 0) ∧
    (timePartial (density ψ) p < 0 →
      ∃ j, 0 < spatialPartial (fun r => current 2 3 1 A ψ r j) j p) := by
  have h := WantedExt.Physics.probability_current_continuity
    Set.univ isOpen_univ Set.univ isOpen_univ Set.ordConnected_univ
    2 3 1 (by norm_num) (by norm_num) φ A ψ hφ.continuousOn hA.continuousOn
    (fun j p _ => hASpace j p) (fun j => (hASpaceCont j).continuousOn)
    (fun p _ => hψTime p) hψTimeCont.continuousOn
    (fun j p _ => hψSpace j p) (fun j => (hψSpaceCont j).continuousOn)
    (fun j k p _ => hψSpaceSpace j k p)
    (fun j k => (hψSpaceSpaceCont j k).continuousOn)
    (fun p _ => by simpa only [one_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show (2 : ℂ) * 2 = 4 by norm_num] using hSchrodinger p) p (by simp)
  dsimp only at h
  constructor
  · intro hρ
    by_contra hn
    have hsum : 0 ≤ ∑ j, spatialPartial (fun r => current 2 3 1 A ψ r j) j p := by
      apply Finset.sum_nonneg
      intro j _
      exact le_of_not_gt (fun hj => hn ⟨j, hj⟩)
    linarith
  · intro hρ
    by_contra hn
    have hsum : (∑ j, spatialPartial (fun r => current 2 3 1 A ψ r j) j p) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      exact le_of_not_gt (fun hj => hn ⟨j, hj⟩)
    linarith

end MathlibExtTest.Physics.ProbabilityCurrentContinuity
