/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Regulatory.GPSMStep
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.WithBot

/-! # GEM's M-step with a k-mer positional prior -/

@[expose] public section

namespace WantedExt.Biology.GEMMStepWanted

open MathlibExt.Probability.FiniteDist (IsDist)
open Cslib.MachineLearning.LatentVariable.ExpectationMaximization (marginal posterior)
open Cslib.Bioinformatics.Regulatory
open scoped BigOperators

/-- The unnormalized negative Dirichlet prior kernel with positional contributions `α`.
It is interpreted on strictly positive mixing weights. -/
noncomputable def positionalPriorKernel {M : ℕ} (αs : ℝ) (α π : Fin M → ℝ) : ℝ :=
  ∏ m, (π m) ^ (-αs + α m)

/-- The truncated weighted-log objective on the whole simplex: a zero probability at an
event with positive surviving weight has value `−∞`; zero-weight terms contribute zero. -/
noncomputable def truncatedObjective {M : ℕ} (αs : ℝ) (counts α π : Fin M → ℝ) :
    WithBot ℝ := by
  classical
  exact if ∀ m, 0 < GPS.survivorWeight αs (fun j => counts j + α j) m → 0 < π m then
    (GPS.truncatedQ αs (fun m => counts m + α m) π : WithBot ℝ)
  else ⊥

/-- **GEM M-step with a k-mer positional prior.** There are finitely many candidate events
and mapped reads, indexed by `Fin M` and `Fin N`; event `m` represents base position `m.val + 1`.
The empirical read likelihoods `p n m` are nonnegative, the initial mixing weights `π` form a
probability vector, and each observed read has positive mixture marginal. Responsibilities
are the existing latent-model posteriors, and `counts m` is their sum over reads.

The count `C m` is the number of bound sequences containing an enriched k-mer whose expected
binding offset maps to event `m`. The positional contributions are proportional to these counts
with a nonnegative scale and tuning parameter `0 ≤ μ < 1`; the proportionality normalization
is left explicit. They satisfy `0 ≤ α m < αs`, with uniform sparsity `αs > 0`.
The prior kernel is `∏ m, π m ^ (-αs + α m)`; its log adds the positional negative Dirichlet
penalty to the expected complete-data mixing-weight log-likelihood.

If some event has `counts m > αs - α m`, applying `GPS.mStep` to `counts + α` gives a
probability vector with coordinates `max (0, counts m - αs + α m)` divided by their positive
total. It maximizes the truncated objective over the simplex. The objective uses the standard
boundary convention `0 * log 0 = 0` and a positive coefficient times `log 0 = −∞`, rather than
the totalized real logarithm at zero. The retained events are exactly its support: an event is
removed precisely when `counts m ≤ αs - α m`.

Source: Y. Guo, S. Mahony and D. K. Gifford, "High resolution genome wide binding event finding
and motif discovery reveals transcription factor spatial binding constraints", PLoS
Computational Biology 8 (2012), e1002638, Methods, "Positional prior generation" and
"Binding event prediction with a positional prior", https://doi.org/10.1371/journal.pcbi.1002638. -/
public theorem_wanted mStep_positionalPrior
    {M N : ℕ} (π : Fin M → ℝ) (p : Fin N → Fin M → ℝ)
    (hπ : IsDist π) (hp : ∀ n m, 0 ≤ p n m)
    (hmarginal : ∀ n, 0 < marginal (fun q n m => q m * p n m) π n)
    (C : Fin M → ℕ) (αs μ scale : ℝ) (α : Fin M → ℝ)
    (hαs : 0 < αs) (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) (hscale : 0 ≤ scale)
    (hαcount : ∀ m, α m = μ * scale * (C m : ℝ))
    (hαbounds : ∀ m, 0 ≤ α m ∧ α m < αs)
    (hsurvives : ∃ m, αs - α m <
      ∑ n, posterior (fun q n m => q m * p n m) π n m) :
    let joint := fun (q : Fin M → ℝ) (n : Fin N) (m : Fin M) => q m * p n m
    let γ := posterior joint π
    let counts := fun m => ∑ n, γ n m
    let πhat := GPS.mStep αs (fun m => counts m + α m)
    (∀ n, marginal joint π n = ∑ m, π m * p n m) ∧
    (∀ n m, γ n m = π m * p n m / ∑ j, π j * p n j) ∧
    (∀ n, IsDist (γ n)) ∧
    (0 < ∑ m, max 0 (counts m - αs + α m)) ∧
    IsDist πhat ∧
    (∀ m, πhat m = max 0 (counts m - αs + α m) /
      ∑ j, max 0 (counts j - αs + α j)) ∧
    (∀ m, πhat m = 0 ↔ counts m ≤ αs - α m) ∧
    Function.support πhat = {m | αs - α m < counts m} ∧
    truncatedObjective αs counts α πhat =
      (GPS.truncatedQ αs (fun m => counts m + α m) πhat : WithBot ℝ) ∧
    IsMaxOn (truncatedObjective αs counts α) {q | IsDist q} πhat ∧
    (∀ q : Fin M → ℝ, (∀ m, 0 < q m) →
      (∑ m, counts m * Real.log (q m)) + Real.log (positionalPriorKernel αs α q) =
        GPS.penalizedQ αs (fun m => counts m + α m) q)

end WantedExt.Biology.GEMMStepWanted
