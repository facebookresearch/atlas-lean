/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.ConditionalMutualInformation

/-!
# Finite-alphabet information rate-distortion function

Distortion takes finite nonnegative values and is therefore bounded on the finite alphabets.
Rates are in bits, as in `InformationTheory.finiteMutualInformation`. The infimum is taken
in the extended nonnegative reals so infeasibility gives infinity rather than zero.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author draft of
  August 16, 2024, Chapter 24, Theorems 24.3–24.4 and 24.8.
-/

@[expose] public section

namespace InformationTheory

open scoped NNReal ENNReal

/-- Expected single-letter distortion for a finite joint law. -/
noncomputable def distortionMean {X Y : Type*} [Fintype X] [Fintype Y]
    (d : X → Y → ℝ≥0) (q : PMF (X × Y)) : ℝ :=
  ∑ xy, (q xy).toReal * d xy.1 xy.2

/-- Infimum of mutual information in bits over reconstruction channels satisfying the
expected distortion budget. The channel chooses a reconstruction conditional on `x`, so
the source law is always `p`. An empty feasible set has infimum infinity. -/
noncomputable def finiteRateDistortion {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ≥0) (D : ℝ) : ℝ≥0∞ :=
  ⨅ (W : X → PMF Y),
    let q := p.bind fun x ↦ (W x).map (Prod.mk x)
    ⨅ (_ : distortionMean d q ≤ D), ENNReal.ofReal (finiteMutualInformation q)

/-- Increasing the distortion budget can only decrease the infimum. -/
theorem finiteRateDistortion_antitone {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ≥0) : Antitone (finiteRateDistortion p d) := by
  intro a b hab
  refine le_iInf fun W ↦ le_iInf fun hw ↦ ?_
  exact iInf_le_of_le W (iInf_le_of_le (hw.trans hab) le_rfl)

/-- No admissible channel gives infinite rate-distortion value as the empty infimum. -/
theorem finiteRateDistortion_eq_top_of_infeasible {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ≥0) (D : ℝ)
    (h : ∀ W : X → PMF Y, D < distortionMean d (p.bind fun x ↦ (W x).map (Prod.mk x))) :
    finiteRateDistortion p d D = ⊤ := by
  unfold finiteRateDistortion
  apply top_unique
  refine le_iInf fun W ↦ le_iInf fun hw ↦ False.elim ?_
  exact (h W).not_ge hw

end InformationTheory
