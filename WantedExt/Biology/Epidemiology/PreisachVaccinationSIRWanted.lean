/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.PreisachVaccinationSIR

/-!
# Periodic orbits and global convergence for the SIR model with Preisach vaccination

The model, its solutions and its endemic equilibria are in
`Domains.Biology.Epidemiology.PreisachVaccinationSIR`, together with Proposition 1 of the source
(`IsSolution.tendsto_of_R0_le_one` and `IsSolution.tendsto_endemic_of_eventually_ne`). This file
records the two main theorems of the source, for `R₀ > 1`:

* `tendsto_endemic_or_periodicOrbit` (Theorem 1): every solution converges either to an endemic
  equilibrium or, in the `(I, S)` plane, to the orbit of a simple periodic solution of the model.
* `tendsto_endemic_of_hasConvexLoops` (Theorem 2): there is a function `L₀` of
  `(β, γ, μ, vNat, M)`, positive whenever `β, γ, μ, M > 0` and `vNat ≥ 0`, such that if the
  hysteresis loops of the Preisach operator are convex (`HasConvexLoops`, assumption (A)) and
  their relative width (`loopWidth`) is below `L₀ β γ μ vNat qMax`, then every solution whose
  densities are periodic on `[0, ∞)` is constant there, and every solution converges to an
  endemic equilibrium.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PreisachVaccinationSIRWanted

open Set Filter MeasureTheory Metric
open scoped Topology
open Domains.Biology.Epidemiology.PreisachVaccinationSIR

/-- **Relative width of the hysteresis loops.** For a simple periodic input oscillating between `I₁`
and `I₂`, the gap between the descending and ascending branches of the Preisach operator at the
input value `x` is `∬ q` over `{I₁ < α₁ < x < α₂ < I₂}`. The loop width is the supremum, over
`0 ≤ I₁ < I₂ ≤ 1`, of the largest gap divided by `I₂ - I₁`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (21)–(22). -/
noncomputable def loopWidth (q : ℝ × ℝ → ℝ) : ℝ :=
  ⨆ p : {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1},
    (⨆ x : Icc p.1.1 p.1.2,
      ∫ α in {α : ℝ × ℝ | p.1.1 < α.1 ∧ α.1 < (x : ℝ) ∧ (x : ℝ) < α.2 ∧ α.2 < p.1.2}, q α) /
      (p.1.2 - p.1.1)

/-- **Convex hysteresis loops.** For every `0 ≤ I₁ < I₂ ≤ 1`, the part of the ascending branch that
varies with the input, `x ↦ ∬ q` over `{I₁ < α₁ < α₂ < x}`, is convex on `[I₁, I₂]`, and the varying
part of the descending branch, `x ↦ ∬ q` over `{I₁ < α₁ < x, α₁ < α₂ < I₂}`, is concave on
`[I₁, I₂]`. This is assumption (A): the input-output loop of the Preisach operator for a simple
periodic input between `I₁` and `I₂` has a convex ascending and a concave descending branch.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, assumption (A) and eq. (17). -/
def HasConvexLoops (q : ℝ × ℝ → ℝ) : Prop :=
  ∀ I₁ I₂ : ℝ, 0 ≤ I₁ → I₁ < I₂ → I₂ ≤ 1 →
    ConvexOn ℝ (Icc I₁ I₂)
        (fun x => ∫ α in {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < α.2 ∧ α.2 < x}, q α) ∧
      ConcaveOn ℝ (Icc I₁ I₂)
        (fun x => ∫ α in {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ α.1 < α.2 ∧ α.2 < I₂}, q α)

/-- **Simple periodic densities.** The pair `(I, S)` is periodic on `[0, ∞)` with some period
`p > 0`, and over one period starting at some `t₀ ≥ 0` the density `I` strictly increases on
`[t₀, t₁]` and strictly decreases on `[t₁, t₀ + p]` for some `t₁ ∈ (t₀, t₀ + p)`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, the definition of simple periodic inputs before eq. (17). -/
def IsSimplePeriodic (I S : ℝ → ℝ) : Prop :=
  ∃ p > 0, (∀ t, 0 ≤ t → I (t + p) = I t ∧ S (t + p) = S t) ∧
    ∃ t₀ ≥ 0, ∃ t₁ ∈ Ioo t₀ (t₀ + p),
      StrictMonoOn I (Icc t₀ t₁) ∧ StrictAntiOn I (Icc t₁ (t₀ + p))

/-- **Poincaré–Bendixson-type alternative.** If `R₀ > 1`, every solution either converges to an
endemic equilibrium (`I → x` and `S → δ / β` for an endemic equilibrium `(x, νₑ)`), or there is a
simple periodic solution `(I', S')` of the model, from some initial state, such that the distance
from `(I t, S t)` to the orbit `{(I' τ, S' τ) : τ ≥ 0}` tends to `0`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, Theorem 1. -/
theorem_wanted tendsto_endemic_or_periodicOrbit {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (hR : 1 < P.R0) (h : IsSolution P ν I S) :
    (∃ x νe, IsEndemicEquilibrium P x νe ∧ Tendsto I atTop (𝓝 x) ∧
        Tendsto S atTop (𝓝 (P.δ / P.β))) ∨
      ∃ ν' I' S', IsSolution P ν' I' S' ∧ IsSimplePeriodic I' S' ∧
        Tendsto (fun t => infDist (I t, S t) ((fun τ => (I' τ, S' τ)) '' Ici 0)) atTop (𝓝 0)

/-- **Global convergence for convex, narrow hysteresis loops.** There is a function `L₀` of
`(β, γ, μ, vNat, M)`, positive whenever `β, γ, μ, M > 0` and `vNat ≥ 0`, with the following
property. If `R₀ > 1`, the hysteresis loops are convex (`HasConvexLoops`) and
`loopWidth q < L₀ β γ μ vNat qMax`, then every solution whose densities `I` and `S` are periodic on
`[0, ∞)` with some period `p > 0` is constant on `[0, ∞)`, and every solution converges to an
endemic equilibrium (`I → x` and `S → δ / β` for an endemic equilibrium `(x, νₑ)`).

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, Theorem 2 and its proof, eqs. (65), (70) and (71). -/
theorem_wanted tendsto_endemic_of_hasConvexLoops :
    ∃ L₀ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
      (∀ β γ μ vNat M : ℝ, 0 < β → 0 < γ → 0 < μ → 0 ≤ vNat → 0 < M →
        0 < L₀ β γ μ vNat M) ∧
      ∀ P : Params, 1 < P.R0 → HasConvexLoops P.q →
        loopWidth P.q < L₀ P.β P.γ P.μ P.vNat P.qMax →
        (∀ (ν : ℝ × ℝ → ℝ) (I S : ℝ → ℝ), IsSolution P ν I S → ∀ p > 0,
          (∀ t, 0 ≤ t → I (t + p) = I t ∧ S (t + p) = S t) →
          ∀ t, 0 ≤ t → I t = I 0 ∧ S t = S 0) ∧
        ∀ (ν : ℝ × ℝ → ℝ) (I S : ℝ → ℝ), IsSolution P ν I S →
          ∃ x νe, IsEndemicEquilibrium P x νe ∧ Tendsto I atTop (𝓝 x) ∧
            Tendsto S atTop (𝓝 (P.δ / P.β))

end WantedExt.Biology.Epidemiology.PreisachVaccinationSIRWanted
