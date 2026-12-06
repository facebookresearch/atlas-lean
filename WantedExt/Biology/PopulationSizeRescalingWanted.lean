/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.DiffusionLimit

@[expose] public section

namespace WantedExt.Biology.PopulationSizeRescalingWanted

open Filter MathlibExt.Biology.PopulationGenetics.Diffusion
open scoped Topology unitInterval

/-- Population-size rescaling preserves `θ = 4Nμ`, `σ = 2Ns`, `ρ = 4Nr` and diffusion
time `τ = t/(2N)`, including demographic epoch times. Every observable depending only on
these quantities and unchanged allele frequencies is consequently invariant. Generation-valued
times, including the neutral pairwise coalescence timescale `2N`, are divided by `Q` and
recovered by multiplication by `Q`.

A single copy instead has frequency `Q/(2N)` after rescaling. The nonneutral Kimura formulas
give the substitution-rate factor `(1 - exp (-2Qs))/(Q * (1 - exp (-2s)))`; neutral rates agree.
For fixed `Q > 1`, this factor tends to one exactly when `Qs` tends to zero, stated for
sequences of nonzero selection coefficients, where the displayed quotient is defined.

`N` is a positive real effective population size; the single-copy formulas have their
probability interpretation when `1/(2(N/Q)) ≤ 1`. The model supplies its admissibility
predicate for per-generation rates; no additional upper bound on selection is imposed.
The observable includes the demographic epoch lengths in diffusion units. This is an
invariance statement for diffusion quantities, not for the finite-population chain;
`tendsto_wfGenerator` supplies the existing neutral generator-limit prerequisite.

Source: A. Dabi and D. R. Schrider, "Population size rescaling significantly biases outcomes
of forward-in-time population genetic simulations", Genetics 229(1) (2025), iyae180,
Introduction, https://doi.org/10.1093/genetics/iyae180. The single-copy and substitution-rate
formulas are consequences of `kimuraFixation_two_mul_mul`. -/
public theorem_wanted scaledParameters_populationSizeRescaling
    (N Q μ s r t : ℝ) (epochLength : ℕ → ℝ) (admissible : ℝ → Prop)
    (hN : 0 < N) (hQ : 1 < Q) (hμ : 0 ≤ μ) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hEpoch : ∀ i, 0 ≤ epochLength i)
    (hRates : admissible μ ∧ admissible |s| ∧ admissible r ∧
      admissible (Q * μ) ∧ admissible (Q * |s|) ∧ admissible (Q * r))
    (hQr : Q * r ≤ 1 / 2) :
    let N' := N / Q
    let μ' := Q * μ
    let s' := Q * s
    let r' := Q * r
    let t' := t / Q
    let p := 1 / (2 * N)
    let p' := 1 / (2 * N')
    (4 * N' * μ' = 4 * N * μ) ∧
    (2 * N' * s' = 2 * N * s) ∧
    (4 * N' * r' = 4 * N * r) ∧
    (t' / (2 * N') = t / (2 * N)) ∧
    (∀ i, (epochLength i / Q) / (2 * N') = epochLength i / (2 * N)) ∧
    (∀ (α : Type*) (ι : Type*) (frequency : ι → unitInterval)
      (F : ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → (ι → unitInterval) → α),
      F (4 * N' * μ') (2 * N' * s') (4 * N' * r') (t' / (2 * N'))
          (fun i => (epochLength i / Q) / (2 * N')) frequency =
        F (4 * N * μ) (2 * N * s) (4 * N * r) (t / (2 * N))
          (fun i => epochLength i / (2 * N)) frequency) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      kimuraFixation (2 * N' * s') x = kimuraFixation (2 * N * s) x) ∧
    (∀ f : ℝ → ℝ, generator (2 * N' * s') f = generator (2 * N * s) f) ∧
    (2 * N' = (2 * N) / Q) ∧
    (∀ a : ℝ, 2 * N' * a = (2 * N * a) / Q ∧ Q * (2 * N' * a) = 2 * N * a) ∧
    (Q * t' = t) ∧
    (∀ i, Q * (epochLength i / Q) = epochLength i) ∧
    (p' = Q * p) ∧ (p' ≠ p) ∧
    (N * s ≠ 0 →
      kimuraFixation (2 * N * s) p =
        (1 - Real.exp (-(2 * s))) / (1 - Real.exp (-(4 * N * s))) ∧
      kimuraFixation (2 * N' * s') p' =
        (1 - Real.exp (-(2 * Q * s))) / (1 - Real.exp (-(4 * N * s))) ∧
      Q⁻¹ * (2 * N' * μ' * kimuraFixation (2 * N' * s') p') =
        (2 * N * μ * kimuraFixation (2 * N * s) p) *
          ((1 - Real.exp (-(2 * Q * s))) / (Q * (1 - Real.exp (-(2 * s)))))) ∧
    (s = 0 →
      kimuraFixation (2 * N' * s') p' = Q * kimuraFixation (2 * N * s) p ∧
      Q⁻¹ * (2 * N' * μ' * kimuraFixation (2 * N' * s') p') =
        2 * N * μ * kimuraFixation (2 * N * s) p) ∧
    (∀ selection : ℕ → ℝ, (∀ n, selection n ≠ 0) →
      (Tendsto (fun n => (1 - Real.exp (-(2 * Q * selection n))) /
          (Q * (1 - Real.exp (-(2 * selection n))))) atTop (𝓝 1) ↔
        Tendsto (fun n => Q * selection n) atTop (𝓝 0)))

end WantedExt.Biology.PopulationSizeRescalingWanted
