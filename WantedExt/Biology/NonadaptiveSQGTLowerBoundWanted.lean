/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli

/-! # Lower bound for nonadaptive semi-quantitative group testing -/

@[expose] public section

namespace WantedExt.Biology.NonadaptiveSQGTLowerBoundWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- The outcomes of fixed pools, with `m` representing at least `m` infections. -/
def outcomes {n t : ℕ} (m : ℕ) (pools : Fin t → Finset (Fin n))
    (infected : Fin n → Bool) : Fin t → Fin (m + 1) :=
  fun j => ⟨min ((pools j).filter (fun i => infected i = true)).card m,
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Whole-vector reconstruction error under independent Bernoulli(`p`) infections.
The finite random seed is independent of infections and selects all pools and the decoder
before any outcomes are observed. A one-point seed gives a deterministic scheme. -/
noncomputable def errorProbability {n t r : ℕ} (m : ℕ) (p : I) (μ : Measure (Fin r))
    (pools : Fin r → Fin t → Finset (Fin n))
    (decode : Fin r → (Fin t → Fin (m + 1)) → (Fin n → Bool)) : ℝ :=
  (μ.prod (Measure.pi fun _ : Fin n => bernoulliMeasure true false p)).real
    {z : Fin r × (Fin n → Bool) | decode z.1 (outcomes m (pools z.1) z.2) ≠ z.2}

/-- For every saturation level `m ≥ 1` and constant infection probability `p ∈ (0,1)`,
there is a positive error threshold depending only on `m` and `p` such that every
nonadaptive semi-quantitative group testing scheme below this threshold uses at least
`n / m` tests. The conclusion `n ≤ m * t` expresses this bound without rounded division.
The threshold is uniform over population sizes, test counts, pools and decoders.
Independent finite randomization is allowed; deterministic schemes use a one-point seed.
All pool families and decoder tables are finite, so any independent randomization can be
represented by a distribution over finitely many such tables.

Source: A. Nambiar, C. Pan, V. Rana and M. Cheraghchi,
"Semi-quantitative group testing for efficient and accurate qPCR screening of pathogens
with a wide range of loads", BMC Bioinformatics 25(1) (2024), 195,
Supplementary Information, Theorem 1 (nonadaptive probabilistic SQGT lower bound),
https://doi.org/10.1186/s12859-024-05798-3 (preprint arXiv:2307.16352). -/
public theorem_wanted nonadaptive_test_lower_bound (m : ℕ) (hm : 1 ≤ m) (p : I)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (n t r : ℕ) (μ : Measure (Fin r)) (hμ : IsProbabilityMeasure μ)
        (pools : Fin r → Fin t → Finset (Fin n))
        (decode : Fin r → (Fin t → Fin (m + 1)) → (Fin n → Bool))
        (herror : errorProbability m p μ pools decode < ε), n ≤ m * t

end WantedExt.Biology.NonadaptiveSQGTLowerBoundWanted
