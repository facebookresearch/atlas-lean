/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.ZeroInflatedPoisson
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.UnitInterval

/-!
# Stationarity of the ARZIMM microbiome model

A strict-sense stationary ergodic abundance process exists for the autoregressive
zero-inflated Poisson mixed-effects model when the interaction matrix has
spectral radius below one and the structural-zero probabilities lie strictly
inside the unit interval.
-/

@[expose] public section

namespace WantedExt.Biology.ArzimmStationarityWanted

open MeasureTheory ProbabilityTheory Matrix

/-- The log-plus-one transform `Ỹ(y) = (log (y₁ + 1), …, log (y_M + 1))` of a
count vector, applied to the previous abundances in the ARZIMM log-means. -/
noncomputable def arzimmLogVec (M : ℕ) (y : Fin M → ℕ) : Fin M → ℝ :=
  fun m => Real.log ((y m : ℝ) + 1)

/-- The ARZIMM one-step conditional law on count vectors: the product over taxa of
zero-inflated Poisson laws `zipMeasure (p m) (exp (θ m))` with log-means
`θ = B *ᵥ Ỹ(y) + c`, where `c` is the known intercept vector absorbing the
covariate term and the subject-level random intercepts. Coordinates are
conditionally independent given the past, as in observation-driven count time
series. -/
noncomputable def arzimmStep (M : ℕ) (B : Matrix (Fin M) (Fin M) ℝ)
    (p : Fin M → unitInterval) (c : Fin M → ℝ) (y : Fin M → ℕ) :
    Measure (Fin M → ℕ) :=
  Measure.pi fun m : Fin M => zipMeasure (p m)
    (Real.toNNReal (Real.exp ((B *ᵥ arzimmLogVec M y + c) m)))

/-- The law `Q` on abundance sequences follows the ARZIMM with interaction matrix
`B`, structural-zero probabilities `p` and intercept vector `c`: after any finite
history `h`, the next count vector has law `arzimmStep B p c` applied to the last
observed vector. -/
def IsArzimmLaw (M : ℕ) (B : Matrix (Fin M) (Fin M) ℝ)
    (p : Fin M → unitInterval) (c : Fin M → ℝ)
    (Q : Measure (ℕ → Fin M → ℕ)) : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → Fin M → ℕ) (k : Fin M → ℕ),
    Q.real {ω | (∀ i : Fin (n + 1), ω i = h i) ∧ ω (n + 1) = k} =
      Q.real {ω | ∀ i : Fin (n + 1), ω i = h i} *
        (arzimmStep M B p c (h (Fin.last n))).real {k}

/-- **Stationarity of the zero-inflated Poisson autoregressive microbiome model.**
For `M ≥ 1` taxa with known structural-zero probabilities `p` and known intercept
vector `c`, if every structural-zero probability lies strictly inside the unit
interval and all eigenvalues of the interaction matrix `B` lie inside the unit
circle (spectral radius below `1`), then there exists a strict-sense stationary
ergodic abundance process following the model.

The interior restriction `0 < p m < 1` follows from the source's finite logit
predictors `logit(p_i) = A W_i + a_i`, which exclude the endpoints; the claim is
not asserted for `p m = 0` or `p m = 1` under the spectral-radius hypothesis
alone.

The eigenvalue-modulus stability summary and the penalized-EM estimation remarks
are context, not conclusions. The hypothesis `0 < M` and the conditional
independence across taxa are the source's standard specification.

Source: L. He, C. Wang, J. Hu, Z. Gao, E. Falcone, S. M. Holland, M. J. Blaser
and H. Li, "ARZIMM: a novel analytic platform for the inference of microbial
interactions and community stability from longitudinal microbiome study",
Frontiers in Genetics 13 (2022), 777877, Materials and Methods, Eqs. (1)-(4),
and "Stability Properties", Theorem 1, https://doi.org/10.3389/fgene.2022.777877. -/
public theorem_wanted arzimm_stationary_ergodic (M : ℕ) (hM : 0 < M)
    (B : Matrix (Fin M) (Fin M) ℝ) (p : Fin M → unitInterval) (c : Fin M → ℝ)
    (hp : ∀ m, 0 < (p m : ℝ) ∧ (p m : ℝ) < 1)
    (hB : spectralRadius ℂ (B.map Complex.ofReal) < 1) :
    ∃ Q : Measure (ℕ → Fin M → ℕ), IsProbabilityMeasure Q ∧
      (∀ k : ℕ, MeasurePreserving (fun ω t => ω (t + k)) Q Q) ∧
      Ergodic (fun ω t => ω (t + 1)) Q ∧
      IsArzimmLaw M B p c Q

end WantedExt.Biology.ArzimmStationarityWanted
