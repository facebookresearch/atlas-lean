/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.MajorityIsLeastStable
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.UniformSpace.Real

@[expose] public section

namespace WantedExt.Probability.NoiseSensitivityAndStability

open BooleanCube Filter
open MathlibExt.Combinatorics.MajorityIsLeastStableAMR127Problem0009Wanted
open scoped Topology

/-- Covariance of the sign-valued output at a uniform cube point and its independently
resampled copy, for resampling probability `ε ∈ [0, 1]`. The empty Fourier coefficient is
its mean and the correlation parameter is `1 - ε`. -/
noncomputable def noiseCovariance {m : ℕ} (f : BoolCube m → Bool) (ε : ℝ) : ℝ :=
  noiseStability (1 - ε) (cubeVal ∘ f) - boolFourierCoeff m (cubeVal ∘ f) ∅ ^ 2

/-- Probability that the Boolean outputs disagree after each coordinate is independently
resampled with probability `ε ∈ [0, 1]`, using the sign encoding of the outputs. -/
noncomputable def noiseDisagreementProbability {m : ℕ}
    (f : BoolCube m → Bool) (ε : ℝ) : ℝ :=
  (1 - noiseStability (1 - ε) (cubeVal ∘ f)) / 2

/-- Asymptotic noise sensitivity: at each fixed resampling probability in `(0, 1)`,
the covariance tends to zero. The sequence is indexed starting at `1`. -/
def IsAsymptoticallyNoiseSensitive {m : ℕ → ℕ}
    (f : (n : ℕ) → BoolCube (m n) → Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    Tendsto (fun n : ℕ => noiseCovariance (f (n + 1)) ε) atTop (𝓝 0)

/-- Asymptotic noise stability: the supremum of the disagreement probabilities over
all positive sequence indices tends to zero as the resampling probability decreases to zero. -/
def IsAsymptoticallyNoiseStable {m : ℕ → ℕ}
    (f : (n : ℕ) → BoolCube (m n) → Bool) : Prop :=
  Tendsto (fun ε : ℝ => ⨆ n : ℕ, noiseDisagreementProbability (f (n + 1)) ε)
    (𝓝[Set.Ioi 0] 0) (𝓝 0)

/-- A sequence of Boolean functions on finite cubes of positive dimensions with
`liminf Var(fₙ) > 0` cannot be both asymptotically noise sensitive and asymptotically
noise stable. Sensitivity and stability are defined above with independent coordinate
resampling and a supremum over every `n ≥ 1` for stability. Outputs are encoded as
`-1` and `1` via `cubeVal`; the `0`/`1` encoding divides covariance and variance by four,
so both asymptotic properties and the nondegeneracy condition are unchanged.

Sources: I. Benjamini, G. Kalai, and O. Schramm, *Noise sensitivity of Boolean functions
and applications to percolation*, Publ. Math. IHÉS 90 (1999), 5–43, §1,
https://doi.org/10.1007/BF02698830; C. Garban and J. E. Steif, *Noise Sensitivity of
Boolean Functions and Percolation*, Cambridge University Press (2015), Chapter I,
Definitions I.9 and I.10, https://doi.org/10.1017/CBO9781139924160. -/
public theorem_wanted not_noiseSensitive_and_noiseStable
    (m : ℕ → ℕ) (f : (n : ℕ) → BoolCube (m n) → Bool)
    (hdim : ∀ n : ℕ, 1 ≤ m (n + 1))
    (hnondegenerate : 0 < liminf (fun n : ℕ => boolVariance (cubeVal ∘ f (n + 1))) atTop) :
    ¬ (IsAsymptoticallyNoiseSensitive f ∧ IsAsymptoticallyNoiseStable f)

end WantedExt.Probability.NoiseSensitivityAndStability
