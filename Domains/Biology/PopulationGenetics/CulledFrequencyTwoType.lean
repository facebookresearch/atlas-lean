/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Tactic.FieldSimp

/-!
# The culled frequency process of a two-type branching population with competition

I. Nuñez and J. L. Pérez study a two-type continuous-state branching process with immigration
and competition: type-`i` mass immigrates at rate `η i`, interacts through locally Lipschitz
drifts `b i j` (competition inside a type, nonnegative cross-type effects), branches with
Gaussian coefficients `c i`, and reproduces by jumps driven by measures `μ i` on
`U₂ = [0,∞)² \ {0}`, with immigration jumps driven by `ν`.

Writing `Z = X¹ + X²` and `R = X¹/Z`, the pair `(R, Z)` is Markov but `R` alone is not. The
**culled** frequency process freezes the total mass at `z`: the chain of parameter `n` waits
an `Exp(n)` time, runs the stopped pair for time `1/n` from the current frequency with total
mass reset to `z`, and jumps to the resulting frequency. Its limit as `n → ∞` is the
frequency process with generator `freqGenerator`, which for polynomial interaction terms is
moment dual to a block-counting chain, and which converges as `z → ∞` to a deterministic
ODE. Existence and uniqueness are stated in martingale-problem form; the Feller property of
the page's item 1 is not stated here.

## Main definitions

* `Model`, `Model.IsAdmissible`: the data of the two-type process and the source's standing
  assumptions.
* `pairGenerator`, `IsPairSolution`, `IsStoppedPairSolution`, `cullTime`, `IsCullKernel`:
  the two-type process, its stopped martingale problem, the culling time and the jump kernel
  of the culling chain.
* `diffusionCoeff`, `selectionDrift`, `interactionDrift`, `freqGenerator`,
  `IsCulledFrequency`: the frequency diffusion coefficient
  `2r(1-r)[(1-r)c₁ + r c₂]/z`, the two drifts, the generator of the frozen-mass frequency
  process of Proposition 3.3, and the martingale problem for it.
* `IsPolynomialInteraction`, `theta`: the polynomial interaction terms of the duality and the
  source's coefficient `θ_k`.
* `lam`, `lamI`, `gam`, `varthetaMu`, `varthetaNu`, `blockRate`: the integrals of the
  source's (4.3)–(4.4) and the rates of the block-counting chain, including the corrected
  upward range the page records.
* `limitDrift`, `IsLimitSolution`: the deterministic large-population limit.

## Main results

* `diffusionCoeff_nonneg`, `diffusionCoeff_eq_zero`: the diffusion coefficient is nonnegative
  on `[0,1]` and vanishes at both ends.
* `theta_eq_zero_of_lt`: `θ_k = 0` for `k` beyond the largest degree, as the page records.

The three theorems — the culled limit, the moment duality and the large-population limit —
are stated in
`WantedExt.Biology.PopulationGenetics.CulledFrequencyTwoTypeWanted`.

## References

* I. Nuñez and J. L. Pérez, "The Frequency Process in a Non-neutral Two-Type Continuous-State
  Branching Process with Competition and Its Genealogy", in *XIV Symposium on Probability and
  Stochastic Processes*, Progress in Probability, Springer (2025), 241–275,
  <https://doi.org/10.1007/978-3-031-96118-2_11>; numbering of arXiv:2406.04255v1,
  <https://arxiv.org/abs/2406.04255v1>: Section 3 (Propositions 3.1–3.3 and Theorem 3.1),
  Section 4 (Theorem 4.1) and Section 5 (Theorem 5.1).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

@[expose] public section

namespace Domains.Biology.PopulationGenetics.CulledFrequencyTwoType

/-- **Data of the two-type branching process with competition**: the immigration rates `η₁`,
`η₂`, the interaction drifts `b i j` (the contribution of type-`j` mass to the growth of type
`i`), the Gaussian branching coefficients `c₁`, `c₂`, the reproduction measures `μ₁`, `μ₂` and
the immigration measure `ν` on `[0,∞)² \ {0}`.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 2 (the model of Ma). -/
structure Model where
  /-- Immigration rate of type `1`. -/
  η₁ : ℝ
  /-- Immigration rate of type `2`. -/
  η₂ : ℝ
  /-- Interaction drifts: `b i j x` is the contribution of type-`j` mass `x` to type `i`. -/
  b : Fin 2 → Fin 2 → ℝ → ℝ
  /-- Gaussian branching coefficient of type `1`. -/
  c₁ : ℝ
  /-- Gaussian branching coefficient of type `2`. -/
  c₂ : ℝ
  /-- Reproduction measure of a type-`1` parent. -/
  μ₁ : Measure (ℝ × ℝ)
  /-- Reproduction measure of a type-`2` parent. -/
  μ₂ : Measure (ℝ × ℝ)
  /-- Immigration jump measure. -/
  ν : Measure (ℝ × ℝ)

namespace Model

variable (M : Model)

/-- The Euclidean norm of a jump `w = (w₁, w₂)`. -/
noncomputable def jumpNorm (w : ℝ × ℝ) : ℝ := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)

/-- **The source's standing assumptions**: nonnegative immigration rates and branching
coefficients; each interaction drift is locally Lipschitz, vanishes on `(-∞, 0]`, and is
nonnegative off the diagonal; and the two integrability conditions on the jump measures.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 2 (the conditions on `b`, `μ`
and `ν`). -/
structure IsAdmissible : Prop where
  /-- The immigration rates are nonnegative. -/
  η_nonneg : 0 ≤ M.η₁ ∧ 0 ≤ M.η₂
  /-- The Gaussian branching coefficients are nonnegative. -/
  c_nonneg : 0 ≤ M.c₁ ∧ 0 ≤ M.c₂
  /-- Each interaction drift is locally Lipschitz. -/
  b_locallyLipschitz : ∀ i j, ∀ x : ℝ, ∃ L : ℝ≥0, ∃ s ∈ nhds x, LipschitzOnWith L (M.b i j) s
  /-- Each interaction drift vanishes on the nonpositive half-line. -/
  b_zero : ∀ i j, ∀ x ≤ (0 : ℝ), M.b i j x = 0
  /-- Cross-type effects are nonnegative. -/
  b_nonneg : ∀ i j, i ≠ j → ∀ x, 0 ≤ M.b i j x
  /-- The jump measures are carried by `[0,∞)² ∖ {0}`. -/
  carried : M.μ₁ {w : ℝ × ℝ | ¬ (0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ 0)} = 0 ∧
    M.μ₂ {w : ℝ × ℝ | ¬ (0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ 0)} = 0 ∧
    M.ν {w : ℝ × ℝ | ¬ (0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ 0)} = 0
  /-- The immigration measure integrates `1 ∧ ‖w‖`. -/
  ν_integrable : Integrable (fun w => min 1 (jumpNorm w)) M.ν
  /-- The reproduction measures integrate `(‖w‖ ∧ ‖w‖²) + w_j` for the other type `j`. -/
  μ_integrable :
    Integrable (fun w : ℝ × ℝ => min (jumpNorm w) (jumpNorm w ^ 2) + w.2) M.μ₁ ∧
      Integrable (fun w : ℝ × ℝ => min (jumpNorm w) (jumpNorm w ^ 2) + w.1) M.μ₂

/-- **The diffusion coefficient of the frequency process at frozen total mass `z`**,
`σ(r)² = 2r(1-r)[(1-r)c₁ + r c₂]/z`.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 3 (the frequency SDE). -/
noncomputable def diffusionCoeff (z r : ℝ) : ℝ :=
  2 * r * (1 - r) * ((1 - r) * M.c₁ + r * M.c₂) / z

/-- **The jump of the frequency** produced by a reproduction event `u = (u₁, u₂)` at
frequency `r`: `r ↦ r + (1 - r)u₁ - r u₂`.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 3. -/
def freqJump (r : ℝ) (u : ℝ × ℝ) : ℝ := r + (1 - r) * u.1 - r * u.2

end Model

/-- **The image of a jump measure under the frequency map** `T^{(z)}_2`,
`w ↦ (w₁/(z + w₁ + w₂), w₂/(z + w₁ + w₂))`.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 4 (the operator `T^{(z)}_2`). -/
noncomputable def freqImage (z : ℝ) (m : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  m.map fun w => (w.1 / (z + w.1 + w.2), w.2 / (z + w.1 + w.2))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The generator of the two-type process** on `[0,∞)²`: immigration and interaction
drifts, the Gaussian branching terms, the reproduction jumps of each type compensated in the
parent's own coordinate, as the source's stochastic equation (2.1) compensates them, and the
immigration jumps.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275, Section 2, the generator of the model of Ma and its equation (2.1)
(numbering of arXiv:2406.04255v1). -/
noncomputable def pairGenerator (M : Model) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (M.η₁ + M.b 0 0 x.1 + M.b 0 1 x.2) * fderiv ℝ f x (1, 0) +
    (M.η₂ + M.b 1 0 x.1 + M.b 1 1 x.2) * fderiv ℝ f x (0, 1) +
    M.c₁ * x.1 * fderiv ℝ (fun y => fderiv ℝ f y (1, 0)) x (1, 0) +
    M.c₂ * x.2 * fderiv ℝ (fun y => fderiv ℝ f y (0, 1)) x (0, 1) +
    x.1 * (∫ w, (f (x + w) - f x - w.1 * fderiv ℝ f x (1, 0)) ∂M.μ₁) +
    x.2 * (∫ w, (f (x + w) - f x - w.2 * fderiv ℝ f x (0, 1)) ∂M.μ₂) +
    ∫ w, (f (x + w) - f x) ∂M.ν

/-- **The two-type process** as a solution of the martingale problem for `pairGenerator`,
with nonnegative coordinates and càdlàg paths: the unstopped notion, kept for reference; the
culling kernel uses the stopped one, which has solutions even when this one does not.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 2. -/
def IsPairSolution (M : Model) (ℱ : Filtration ℝ≥0 mΩ) (prob : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ × ℝ) : Prop :=
  (∀ t ω, 0 ≤ (X t ω).1 ∧ 0 ≤ (X t ω).2) ∧ Adapted ℱ X ∧
    (∀ ω, ∀ t : ℝ≥0, Filter.Tendsto (fun s : ℝ≥0 => X s ω) (nhdsWithin t (Ici t))
      (nhds (X t ω))) ∧
    (∀ ω, ∀ t : ℝ≥0, 0 < t → ∃ l : ℝ × ℝ,
      Filter.Tendsto (fun s : ℝ≥0 => X s ω) (nhdsWithin t (Iio t)) (nhds l)) ∧
    ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Martingale (fun t ω => f (X t ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), pairGenerator M f (X (Real.toNNReal s) ω)) ℱ prob

/-- **The total mass** of a two-type state. -/
noncomputable def totalMass (x : ℝ × ℝ) : ℝ := x.1 + x.2

/-- **The frequency of type `1`** in a two-type state, with Lean's convention
`frequency (0, 0) = 0`. -/
noncomputable def frequency (x : ℝ × ℝ) : ℝ := x.1 / (x.1 + x.2)

/-- **The culling time** `τ = τ⁻_ε ∧ τ⁺_L`: the first time the total mass hits `ε` or exceeds
`L`.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 3 (the stopped pair). -/
noncomputable def cullTime (ε L : ℝ) (X : ℝ≥0 → Ω → ℝ × ℝ) (ω : Ω) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | ∃ t : ℝ≥0, (t : ℝ≥0∞) = s ∧
    (totalMass (X t ω) = ε ∨ L < totalMass (X t ω))}

/-- **The two-type process stopped at the culling time** as a solution of the martingale
problem for `pairGenerator` up to `τ`, with nonnegative coordinates and right-continuous
paths: the
process is constant after `τ` and the compensated test functional is a martingale. Stopping
makes the notion non-vacuous even when the unstopped process explodes, which is how the
source's Proposition 3.1 uses it.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 3, Proposition 3.1, after
Ma (2014), Theorems 3.1–3.2. -/
def IsStoppedPairSolution (M : Model) (ε L : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (prob : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ × ℝ) : Prop :=
  (∀ t ω, 0 ≤ (X t ω).1 ∧ 0 ≤ (X t ω).2) ∧ Adapted ℱ X ∧
    (∀ ω, ∀ t : ℝ≥0, Filter.Tendsto (fun s : ℝ≥0 => X s ω) (nhdsWithin t (Ici t))
      (nhds (X t ω))) ∧
    (∀ ω, ∀ t : ℝ≥0, (cullTime ε L X ω) ≤ (t : ℝ≥0∞) →
      X t ω = X (ENNReal.toNNReal (cullTime ε L X ω)) ω) ∧
    ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Martingale (fun t ω => f (X t ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..((min (t : ℝ≥0∞) (cullTime ε L X ω)).toReal),
          pairGenerator M f (X (Real.toNNReal s) ω)) ℱ prob

/-- **The culling kernel** `ρ^{(z,n)}(r, ·)` of the page: the law of the frequency of the
stopped pair at time `1/n ∧ τ`, started from frequency `r` and total mass `z`. The condition
is imposed on every solution of the martingale problem **stopped at `τ`** started there — a
notion that has solutions, unique in law, even when the unstopped process explodes — and the
minimum is taken in `ℝ≥0∞`, so a path that is never culled is sampled at `1/n`.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 3, the definition of
`\bar R^{(z,n)}`. -/
def IsCullKernel (M : Model) (z ε L : ℝ) (n : ℕ) (ρ : ℝ → Measure ℝ) : Prop :=
  ∀ r ∈ Icc (0 : ℝ) 1, ∀ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (prob : Measure Ω')
    (ℱ : @Filtration Ω' ℝ≥0 _ mΩ') (X : ℝ≥0 → Ω' → ℝ × ℝ),
    IsProbabilityMeasure prob → IsStoppedPairSolution M ε L ℱ prob X →
      (∀ ω, X 0 ω = (r * z, (1 - r) * z)) →
      ρ r = prob.map fun ω =>
        frequency (X (ENNReal.toNNReal (min ((n : ℝ≥0∞))⁻¹ (cullTime ε L X ω))) ω)

/-- **The selection drift** of the frequency process, `(2/z)(c₂ - c₁) r(1 - r)`: the term
Itô's formula produces from the two Gaussian branching coefficients.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275, Section 3, Proposition 3.3 (numbering of arXiv:2406.04255v1). -/
noncomputable def selectionDrift (M : Model) (z r : ℝ) : ℝ :=
  2 * (M.c₂ - M.c₁) * r * (1 - r) / z

/-- **The interaction and immigration drift** of the frequency process at frozen mass `z`. -/
noncomputable def interactionDrift (M : Model) (z r : ℝ) : ℝ :=
  (M.η₁ * (1 - r) - M.η₂ * r) / z +
    (M.b 0 0 (r * z) * (1 - r) + M.b 0 1 ((1 - r) * z) * (1 - r) -
      M.b 1 1 ((1 - r) * z) * r - M.b 1 0 (r * z) * r) / z

/-- **The generator of the frequency process at frozen total mass `z`**: the drift from
immigration and interaction, the selection drift, the diffusion term with coefficient
`diffusionCoeff`, and the reproduction and immigration jumps, each reproduction integral
compensated in the parent's own coordinate as the source's computation leaves it.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275, Section 3, Proposition 3.3 (numbering of arXiv:2406.04255v1). -/
noncomputable def freqGenerator (M : Model) (z : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (interactionDrift M z r + selectionDrift M z r) * deriv f r +
    M.diffusionCoeff z r / 2 * deriv (deriv f) r +
    z * r * (∫ u, (f (Model.freqJump r u) - f r -
      (1 - r) * u.1 / (1 - u.1 - u.2) * deriv f r) ∂(freqImage z M.μ₁)) +
    z * (1 - r) * (∫ u, (f (Model.freqJump r u) - f r +
      r * u.2 / (1 - u.1 - u.2) * deriv f r) ∂(freqImage z M.μ₂)) +
    ∫ u, (f (Model.freqJump r u) - f r) ∂(freqImage z M.ν)

/-- **The culled frequency process** as a solution of the martingale problem for
`freqGenerator`, with values in `[0,1]`.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275, Section 3, Proposition 3.3 (the Feller property and the
generator) (numbering of arXiv:2406.04255v1). -/
def IsCulledFrequency (M : Model) (z : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (prob : Measure Ω)
    (R : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t ω, R t ω ∈ Icc (0 : ℝ) 1) ∧ Adapted ℱ R ∧
    (∀ ω, ∀ t : ℝ≥0, Filter.Tendsto (fun s : ℝ≥0 => R s ω) (nhdsWithin t (Ici t))
      (nhds (R t ω))) ∧
    (∀ ω, ∀ t : ℝ≥0, 0 < t → ∃ l : ℝ, Filter.Tendsto (fun s : ℝ≥0 => R s ω)
      (nhdsWithin t (Iio t)) (nhds l)) ∧
    ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Martingale (fun t ω => f (R t ω) - f (R 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), freqGenerator M z f (R (Real.toNNReal s) ω)) ℱ prob

/-- **Polynomial interaction terms** (the source's assumption (AP) for the duality): on the
nonnegative half-line — where the drifts are not forced to vanish — each `b i j` is the
polynomial with coefficients `a i j k` of degree at most `deg i j`.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 4, assumption (AP). -/
def IsPolynomialInteraction (M : Model) (a : Fin 2 → Fin 2 → ℕ → ℝ) (deg : Fin 2 → Fin 2 → ℕ) :
    Prop :=
  ∀ i j, ∀ x : ℝ, 0 ≤ x → M.b i j x = ∑ k ∈ Finset.range (deg i j + 1), a i j k * x ^ k

/-- **The source's coefficient `θ_k`** of the upward rates, an alternating combination of the
polynomial coefficients.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 4, the display defining
`θ_k`. -/
noncomputable def theta (a : Fin 2 → Fin 2 → ℕ → ℝ) (deg : Fin 2 → Fin 2 → ℕ) (z : ℝ)
    (k : ℕ) : ℝ :=
  (if k < deg 0 0 then a 0 0 (k + 1) * z ^ k else 0) -
    (if k ≤ deg 0 0 then a 0 0 k * z ^ (k - 1) else 0) -
    (if k ≤ deg 1 0 then a 1 0 k * z ^ (k - 1) else 0) +
    (if k ≤ deg 1 1 then
      (-1) ^ (k + 1) * ∑ l ∈ Finset.Icc k (deg 1 1), (l.choose k : ℝ) * a 1 1 l * z ^ (l - 1)
      else 0) +
    (if k < deg 0 1 then
      (-1) ^ (k + 1) *
        ∑ l ∈ Finset.Icc (k + 1) (deg 0 1), ((l + 1).choose (k + 1) : ℝ) * a 0 1 l * z ^ (l - 1)
      else 0) +
    (if k ≤ deg 0 1 then (-1) ^ (k + 1) * a 0 1 k * z ^ (k - 1) else 0)

/-- **The integrals `λ^i_{n,k}`** of the source's (4.3), against the frequency image of a
reproduction or immigration measure. -/
noncomputable def lam (z : ℝ) (m : Measure (ℝ × ℝ)) (n k : ℕ) : ℝ :=
  ∫ u, u.1 ^ k * (1 - u.1 - u.2) ^ (n - k) ∂(freqImage z m)

/-- **The integrals `γ^i_n`** of the source's (4.4). -/
noncomputable def gam (z : ℝ) (m : Measure (ℝ × ℝ)) (i : Fin 2) (n : ℕ) : ℝ :=
  ∫ u, (1 - (1 - u.1 - u.2) ^ n -
    n * (if i = 0 then u.1 else u.2) / (1 - u.1 - u.2)) ∂(freqImage z m)

/-- **The integrals `ϑ_{n,·}`** of the source's (4.4), which carry the rate to the cemetery. -/
noncomputable def vartheta (z : ℝ) (m : Measure (ℝ × ℝ)) (n : ℕ) : ℝ :=
  ∫ u, (1 - (1 - u.2) ^ n) ∂(freqImage z m)

/-- **The downward rates of the block-counting chain**, for `0 ≤ m < n`.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 4, equation (4.5). -/
noncomputable def rateDown (M : Model) (a : Fin 2 → Fin 2 → ℕ → ℝ) (z : ℝ) (n m : ℕ) : ℝ :=
  (if m = n - 1 then
    (n.choose 2 : ℝ) * (2 * M.c₁ / z) + n * (a 0 0 0 + M.b 0 1 z + M.η₁) / z else 0) +
  (if 0 < m then
    (n.choose (n - m + 1) : ℝ) * z *
      (lam z M.μ₁ n (n - m + 1) - lam z M.μ₂ n (n - m + 1)) else 0) +
  (n.choose (n - m) : ℝ) * (z * lam z M.μ₂ n (n - m) + lam z M.ν n (n - m))

/-- **The upward rates of the block-counting chain**, for `n < m ≤ n + (m̃ ∨ 1)`. The page
corrects the source's range, which is empty when every interaction term is constant and would
then drop the `m = n + 1` transition.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 4, equation (4.5), with the
range corrected as the page records. -/
noncomputable def rateUp (M : Model) (a : Fin 2 → Fin 2 → ℕ → ℝ) (deg : Fin 2 → Fin 2 → ℕ)
    (z : ℝ) (n m : ℕ) : ℝ :=
  (if m = n + 1 then
    ((n + 1).choose 2 : ℝ) * (2 * (M.c₁ - M.c₂) / z) -
      z * (gam z M.μ₁ 0 n - gam z M.μ₂ 1 n) else 0) +
    n * theta a deg z (m - n)

/-- **The rate to the cemetery** of the block-counting chain.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 4, equation (4.5) (the page
notes that the source writes its condition as `j = †`, a typo for `m = †`). -/
noncomputable def rateDagger (M : Model) (a : Fin 2 → Fin 2 → ℕ → ℝ) (z : ℝ) (n : ℕ) : ℝ :=
  z * vartheta z M.μ₁ n + vartheta z M.ν n +
    n * (a 1 1 0 + M.b 1 0 z + M.η₂) / z

/-- **The drift of the large-population limit**, with `β i j` the limits of the rescaled
interaction terms and the last two terms the mean cross-type production.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 5, Theorem 5.1. -/
noncomputable def limitDrift (M : Model) (β : Fin 2 → Fin 2 → ℝ → ℝ) (r : ℝ) : ℝ :=
  β 0 0 r * (1 - r) - β 1 1 (1 - r) * r + β 0 1 (1 - r) * (1 - r) - β 1 0 r * r +
    (1 - r) ^ 2 * (∫ w, w.1 ∂M.μ₂) - r ^ 2 * (∫ w, w.2 ∂M.μ₁)

/-- **The large-population limit** as a solution of the limiting ODE on `[0, ∞)`.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 5, Theorem 5.1. -/
def IsLimitSolution (M : Model) (β : Fin 2 → Fin 2 → ℝ → ℝ) (r : ℝ) (R : ℝ → ℝ) : Prop :=
  R 0 = r ∧ ∀ t, 0 ≤ t → HasDerivWithinAt R (limitDrift M β (R t)) (Ici 0) t

namespace Model

variable {M : Model} (hM : M.IsAdmissible)
include hM

/-- **The diffusion coefficient is nonnegative** on `[0,1]` for a positive total mass. -/
theorem diffusionCoeff_nonneg {z r : ℝ} (hz : 0 < z) (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ M.diffusionCoeff z r := by
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨hc₁, hc₂⟩ := hM.c_nonneg
  have h1 : 0 ≤ (1 - r) * M.c₁ + r * M.c₂ := by
    have : 0 ≤ 1 - r := by linarith
    positivity
  have h2 : 0 ≤ 2 * r * (1 - r) := by nlinarith
  rw [Model.diffusionCoeff]
  positivity

end Model

/-- **The diffusion coefficient vanishes at both ends** of the unit interval. -/
theorem diffusionCoeff_eq_zero (M : Model) (z : ℝ) :
    M.diffusionCoeff z 0 = 0 ∧ M.diffusionCoeff z 1 = 0 := by
  constructor <;> simp [Model.diffusionCoeff]

/-- **`θ_k` vanishes beyond the largest degree**, as the page records: every indicator in its
definition then fails.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275 (numbering of arXiv:2406.04255v1), Section 4 (the page's remark that
`θ_k = 0` for `k` beyond the largest degree). -/
theorem theta_eq_zero_of_lt (a : Fin 2 → Fin 2 → ℕ → ℝ) (deg : Fin 2 → Fin 2 → ℕ) (z : ℝ)
    {k : ℕ} (hk : deg 0 0 < k) (hk' : deg 1 0 < k) (hk'' : deg 1 1 < k)
    (hk''' : deg 0 1 < k) : theta a deg z k = 0 := by
  have h1 : ¬ k < deg 0 0 := by omega
  have h2 : ¬ k ≤ deg 0 0 := by omega
  have h3 : ¬ k ≤ deg 1 0 := by omega
  have h4 : ¬ k ≤ deg 1 1 := by omega
  have h5 : ¬ k < deg 0 1 := by omega
  have h6 : ¬ k ≤ deg 0 1 := by omega
  simp [theta, h1, h2, h3, h4, h5, h6]

end Domains.Biology.PopulationGenetics.CulledFrequencyTwoType
