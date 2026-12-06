/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.PoissonLogConcave
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.PoissonLogConcaveWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.Omics.PoissonLogConcave
open scoped ENNReal

/-- The concave sequences on a grid of `Q + 1` equally spaced points: the sequences
`ψ : Fin (Q + 1) → ℝ` whose increments `ψ (q + 1) - ψ q` are nonincreasing in `q`. -/
def concaveSequences (Q : ℕ) : Set (Fin (Q + 1) → ℝ) :=
  {ψ | Antitone fun q : Fin Q => ψ q.succ - ψ q.castSucc}

/-- `ψ` is a maximum-likelihood estimate over the concave grid log-densities: a concave sequence
that maximizes the quadrature log-likelihood `gridLogLikelihood η n` of the count histogram `n`
on the grid `η` over `concaveSequences Q`. -/
def IsMaximumLikelihoodEstimate {Q : ℕ} (η : Fin (Q + 1) → ℝ)
    (n : ℕ →₀ ℕ) (ψ : Fin (Q + 1) → ℝ) : Prop :=
  ψ ∈ concaveSequences Q ∧ IsMaxOn (gridLogLikelihood η n) (concaveSequences Q) ψ

/-- Euclidean projection onto concave sequences, expressed as concave regression. -/
def IsConcaveProjection (Q : ℕ)
    (project : (Fin (Q + 1) → ℝ) → (Fin (Q + 1) → ℝ)) : Prop :=
  ∀ v, project v ∈ concaveSequences Q ∧
    IsMinOn (fun u => ∑ q, (u q - v q) ^ 2) (concaveSequences Q) (project v)

/-- Accelerated proximal gradient ascent with input step sizes and momentum coefficients:
`u 0 = y 0 = ψ₀`; `u (k + 1) = project (y k + step k • g)`, where `g q` is the derivative of
`gridLogLikelihood η n` in coordinate `q` at `y k`; and
`y (k + 1) = u (k + 1) + momentum k • (u (k + 1) - u k)`. `u` records the projected iterates and
`y` the extrapolated points; the predicate records the update and its projection step, with no
schedule or convergence guarantee. -/
def IsAcceleratedProximalAscent {Q : ℕ} (η : Fin (Q + 1) → ℝ) (n : ℕ →₀ ℕ)
    (project : (Fin (Q + 1) → ℝ) → (Fin (Q + 1) → ℝ))
    (step momentum : ℕ → ℝ) (ψ₀ : Fin (Q + 1) → ℝ)
    (u y : ℕ → Fin (Q + 1) → ℝ) : Prop :=
  u 0 = ψ₀ ∧ y 0 = ψ₀ ∧ ∀ k : ℕ,
    u (k + 1) = project (fun q => y k q + step k *
      deriv (fun t => gridLogLikelihood η n (Function.update (y k) q t)) (y k q)) ∧
    y (k + 1) = fun q => u (k + 1) q + momentum k * (u (k + 1) q - u k q)

/-- **Poisson log-concave read-count model and quadrature estimation.**
The independent latent log-rates have law `Measure.pi (fun _ => volume.tilted φ)`,
whose one-base density is `exp (φ λ) / ∫ t, exp (φ t)`. Given the log-rates, counts
are independent Poisson variables with rates `exp λ`. Their compound marginal is
`marginal φ x`, the ratio of Lebesgue integrals
`(∫ λ, exp (x * λ - exp λ) / x! * exp (φ λ)) / ∫ λ, exp (φ λ)`.
Integrability of `exp ∘ φ` supplies the normalizable density assumed by the source.

The `Q + 1` points form a nonempty increasing equally spaced grid (`h > 0`). The finite
histogram `n` includes zero-read bases. Replacing integrals by unweighted sums gives
`gridMarginal` and `gridLogLikelihood`; the estimate maximizes the latter over
`concaveSequences Q`. Samples of a concave `φ` satisfy this constraint.
For every grid log-density `ψ`, the coordinate derivative is posterior expected
occupancy minus prior predicted occupancy, with Poisson weights
`exp (x * η q - exp (η q)) / x!`.

Concave regression supplies the Euclidean projection used in accelerated proximal
ascent. Positive step sizes and nonnegative momentum below one are input parameters;
the statement specifies feasible updates, without an optimality or convergence claim
for the iterates. An estimate is characterized by `IsMaximumLikelihoodEstimate`.

Source: T. B. Hashimoto, M. D. Edwards and D. K. Gifford,
"Universal count correction for high-throughput sequencing", PLoS Computational Biology
10 (2014), e1003494, Results "Read counts in sequencing data are highly overdispersed"
and Methods "Poisson log-concave distributions",
https://doi.org/10.1371/journal.pcbi.1003494, PMCID PMC3945112. -/
theorem_wanted poisson_log_concave_model (φ : ℝ → ℝ)
    (hconcave : ConcaveOn ℝ Set.univ φ)
    (hintegrable : Integrable fun r => Real.exp (φ r))
    (Q : ℕ) (η : Fin (Q + 1) → ℝ) (a h : ℝ) (hpositive : 0 < h)
    (hgrid : ∀ q, η q = a + (q : ℕ) * h) (n : ℕ →₀ ℕ) :
    IsProbabilityMeasure (volume.tilted φ) ∧
    (∀ G : ℕ, iIndepFun (fun i : Fin G => fun r : Fin G → ℝ => r i)
      (Measure.pi fun _ : Fin G => volume.tilted φ)) ∧
    (∀ G : ℕ, ∀ x : Fin G → ℕ,
      ((Measure.pi fun _ : Fin G => volume.tilted φ).bind
        (fun r => Measure.pi fun i : Fin G => poissonMeasure (Real.exp (r i)).toNNReal))
          {x} = ∏ i, ENNReal.ofReal (marginal φ (x i))) ∧
    HasSum (marginal φ) 1 ∧
    (fun q => φ (η q)) ∈ concaveSequences Q ∧
    (∀ ψ : Fin (Q + 1) → ℝ, HasSum (gridMarginal η ψ) 1 ∧
      gridLogLikelihood η n ψ =
        ∑ x ∈ n.support, (n x : ℝ) * Real.log (gridMarginal η ψ x)) ∧
    (∀ ψ : Fin (Q + 1) → ℝ, IsMaximumLikelihoodEstimate η n ψ ↔
      ψ ∈ concaveSequences Q ∧ ∀ χ ∈ concaveSequences Q,
        (∑ x ∈ n.support, (n x : ℝ) * Real.log (gridMarginal η χ x)) ≤
          ∑ x ∈ n.support, (n x : ℝ) * Real.log (gridMarginal η ψ x)) ∧
    (∀ ψ : Fin (Q + 1) → ℝ, ∀ q : Fin (Q + 1),
      HasDerivAt (fun t => gridLogLikelihood η n (Function.update ψ q t))
        ((∑ x ∈ n.support, (n x : ℝ) *
          (Real.exp (x * η q - Real.exp (η q)) / x.factorial * Real.exp (ψ q) /
            ∑ q', Real.exp (x * η q' - Real.exp (η q')) / x.factorial * Real.exp (ψ q'))) -
          (∑ x ∈ n.support, (n x : ℝ)) *
            (Real.exp (ψ q) / ∑ q', Real.exp (ψ q'))) (ψ q)) ∧
    (∃ project : (Fin (Q + 1) → ℝ) → (Fin (Q + 1) → ℝ),
      IsConcaveProjection Q project ∧
      ∀ (step momentum : ℕ → ℝ), (∀ k, 0 < step k) →
        (∀ k, 0 ≤ momentum k ∧ momentum k < 1) →
        ∀ ψ₀ ∈ concaveSequences Q, ∃ u y : ℕ → Fin (Q + 1) → ℝ,
          IsAcceleratedProximalAscent η n project step momentum ψ₀ u y ∧
          ∀ k, u k ∈ concaveSequences Q)

end WantedExt.Biology.PoissonLogConcaveWanted
