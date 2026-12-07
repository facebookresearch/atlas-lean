/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.Constructions

/-!
# Closed-form extinction probabilities for an SIV model with free virus

The two-type branching approximation of the salmon ISAv SIV model and its
explicit extinction probabilities.
-/

@[expose] public section

namespace WantedExt.Biology.SIVFreeVirusExtinctionWanted

open Filter Topology

/-- Disease-free susceptible level `Sbar = β / μ`: the susceptible equilibrium of the
SIV system with susceptible birth rate `β` and density-dependent mortality `μ`. -/
noncomputable def Sbar (β μ : ℝ) : ℝ := β / μ

/-- Basic reproduction number `R0 = (δ + ω) * β / (α * ω * μ)` of the SIV model with
infected-host mortality `α`, viral clearance rate `ω` and shedding rate `δ`. This is the
deterministic threshold: the disease-free equilibrium is globally asymptotically stable
if and only if `R0 ≤ 1` (background context, not formalized here). -/
noncomputable def R0 (β μ α ω δ : ℝ) : ℝ := (δ + ω) * β / (α * ω * μ)

/-- Offspring generating function of the embedded two-type Galton–Watson process for
`(I, V)`, freezing `S ≡ Sbar`:
`F₁(u₁,u₂) = (α + δ u₁ u₂ + Sbar u₁²) / (α + δ + Sbar)` and
`F₂(u₁,u₂) = (ω + Sbar u₁ u₂) / (ω + Sbar)`.
An infected host dies, sheds a virion (offspring of types 1 and 2) or infects a
susceptible (two type-1 offspring) with probabilities proportional to `α, δ, Sbar`;
a virion is cleared or infects (offspring of types 1 and 2) with probabilities
proportional to `ω, Sbar`. A quotient whose denominator vanishes is taken to be `0`.
Milliken (Section 3 of arXiv:1611.04406) takes `β, μ, α, ω, δ` positive, and then every
denominator is positive. -/
noncomputable def offspringGF (β μ α ω δ : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun u =>
    ((α + δ * u.1 * u.2 + Sbar β μ * u.1 ^ 2) / (α + δ + Sbar β μ),
      (ω + Sbar β μ * u.1 * u.2) / (ω + Sbar β μ))

/-- Mean matrix of `offspringGF` (its Jacobian at `(1, 1)`), indexed by `Fin 2`:
row 0 is `((δ + 2 Sbar) / (α + δ + Sbar), δ / (α + δ + Sbar))` and row 1 is
`(Sbar / (ω + Sbar), Sbar / (ω + Sbar))`. Under positive parameters every entry is
positive, so the matrix is primitive (already at exponent one). -/
noncomputable def meanMatrix (β μ α ω δ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 then (δ + 2 * Sbar β μ) / (α + δ + Sbar β μ)
      else δ / (α + δ + Sbar β μ)
    else if j.val = 0 then Sbar β μ / (ω + Sbar β μ)
    else Sbar β μ / (ω + Sbar β μ)

/-- Closed-form extinction probability starting from one infected host (supercritical
case): `q₁ = (α + δ + ω + Sbar - √D) / (2 Sbar)` with
`D = (α - (ω + Sbar))² + δ (δ + 2 (α + ω + Sbar))`. -/
noncomputable def q1closed (β μ α ω δ : ℝ) : ℝ :=
  (α + δ + ω + Sbar β μ -
    Real.sqrt ((α - (ω + Sbar β μ)) ^ 2 + δ * (δ + 2 * (α + ω + Sbar β μ)))) /
    (2 * Sbar β μ)

/-- Closed-form extinction probability starting from one virion (supercritical case):
`q₂ = ω / (ω + Sbar (1 - q₁))`, with `q₁` from `q1closed`. -/
noncomputable def q2closed (β μ α ω δ : ℝ) : ℝ :=
  ω / (ω + Sbar β μ * (1 - q1closed β μ α ω δ))

/-- **Closed-form outbreak extinction probability for the SIV model with free virus.**
For positive rates `β, μ, α, ω, δ`, the mean matrix of the two-type branching
approximation is strictly positive (hence primitive). The extinction probabilities
`(q₁, q₂)` — the limits of the extinction-by-generation-`n` probabilities
`F^[n](0, 0)` — satisfy: if `R0 ≤ 1` then `(q₁, q₂) = (1, 1)` (almost sure extinction);
if `R0 > 1` then `(q₁, q₂)` is a fixed point of `F` in `(0, 1)²`, given by
`q1closed` and `q2closed`, and the extinction probability from `j₁` infected hosts
and `j₂` virions is `q₁^j₁ * q₂^j₂`.

The deterministic claim that the disease-free equilibrium `(Sbar, 0, 0)` is globally
asymptotically stable if and only if `R0 ≤ 1` is background context and is not
formalized here.

Sources: E. Milliken, "The Probability of Extinction of Infectious Salmon Anemia
Virus in One and Two Patches", Bulletin of Mathematical Biology 79 (2017),
2887–2904, https://doi.org/10.1007/s11538-017-0355-5 (published version of
arXiv:1611.04406); E. Milliken, "The probability of extinction of ISAv in one and
two patches", arXiv 2016, Theorem 2.1 (multitype branching extinction criterion)
and Section 3 (one-patch SIV model, generating function and closed-form extinction
probabilities), https://doi.org/10.48550/arXiv.1611.04406. -/
public theorem_wanted extinctionProb_closedForm (β μ α ω δ : ℝ)
    (hβ : 0 < β) (hμ : 0 < μ) (hα : 0 < α) (hω : 0 < ω) (hδ : 0 < δ) :
    (∀ i j, 0 < meanMatrix β μ α ω δ i j) ∧
    (R0 β μ α ω δ ≤ 1 →
      Tendsto (fun n : ℕ => (offspringGF β μ α ω δ)^[n] (0, 0)) atTop (𝓝 (1, 1))) ∧
    (1 < R0 β μ α ω δ →
      Tendsto (fun n : ℕ => (offspringGF β μ α ω δ)^[n] (0, 0)) atTop
        (𝓝 (q1closed β μ α ω δ, q2closed β μ α ω δ)) ∧
      offspringGF β μ α ω δ (q1closed β μ α ω δ, q2closed β μ α ω δ) =
        (q1closed β μ α ω δ, q2closed β μ α ω δ) ∧
      0 < q1closed β μ α ω δ ∧ q1closed β μ α ω δ < 1 ∧
      0 < q2closed β μ α ω δ ∧ q2closed β μ α ω δ < 1 ∧
      ∀ j₁ j₂ : ℕ, Tendsto
        (fun n : ℕ => ((offspringGF β μ α ω δ)^[n] (0, 0)).1 ^ j₁ *
          ((offspringGF β μ α ω δ)^[n] (0, 0)).2 ^ j₂)
        atTop (𝓝 ((q1closed β μ α ω δ) ^ j₁ * (q2closed β μ α ω δ) ^ j₂)))

end WantedExt.Biology.SIVFreeVirusExtinctionWanted
