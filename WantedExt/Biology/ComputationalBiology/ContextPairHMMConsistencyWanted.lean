/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.HMM.ContextPairHMM
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Consistency of maximum likelihood in context-dependent pair HMMs

Arribas-Gil and Matias (arXiv:1107.2798, 2011), Section 3: for the context-dependent pair HMM
(`Cslib.Bioinformatics.HMM.ContextPairHMM`, with the parameter
`ContextPairHMM.Param` `θ = (π, f, g, h, h̃)`), the normalized criterion `t⁻¹ w_t(θ)` along the
true alignment converges, its limit is largest at the true parameter, and maximizers of the
criterion over a reparametrized model converge to the true parameter.

The observed data are modelled by random steps `e ω : ℕ → PairState` of the hidden path and
random letter sequences `x ω, y ω : ℕ → α`. `IsPathLaw θ₀ P e x y` says that for every `t` the
alignment `pathAlignment (e ω) (x ω) (y ω) t` of the first `t` steps (the path with the letters
it reads) has the law given by the joint weights `θ₀.toHMM.alignProb` of the true parameter
`θ₀`. The criterion along the true alignment is `w_t(θ) = θ.pathCriterion (e ω) (x ω) (y ω) t`.

Part 3 of the theorem (uniform equicontinuity of `t⁻¹ w_t` on `Θ_δ`) is proved for every path
and letter sequences: `ContextPairHMM.Param.uniformEquicontinuous_pathCriterion`, with the
explicit modulus `ContextPairHMM.Param.abs_pathCriterion_div_sub_le`. The superadditivity
inequality behind part 1 is `ContextPairHMM.Param.criterion_append_ge`.

## Main statements

* `tendsto_pathCriterion_div`: part 1, almost sure and `L¹` convergence of `t⁻¹ w_t(θ)` to the
  limit `w(θ)` of `t⁻¹ E w_t(θ)`.
* `limit_le_limit_true`: part 2, `w(θ) ≤ w(θ₀)`, strictly under condition (A) or (B).
* `tendsto_estimator`, `tendsto_posterior`: the corollary, for a continuous reparametrization
  `β ↦ θ(β)` whose set `B_δ = {β | θ(β) ∈ Θ_δ}` is compact.

The first column of an alignment is weighted by the stationary law of `π` and the
context-free emissions (`ContextPairHMM.toAutomaton`). Part 1 is stated with the limit of
`t⁻¹ E w_t(θ)`; the supremum form of that limit is not part of the statement. The corollary
assumes `B_δ` compact.

## References

* A. Arribas-Gil and C. Matias, *A context dependent pair hidden Markov model for statistical
  alignment*, arXiv:1107.2798 (2011), Sections 2 and 3.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted

open MeasureTheory Filter Topology
open Cslib.Algorithms.Lean Cslib.Bioinformatics.HMM Cslib.Bioinformatics.HMM.ContextPairHMM

variable {α : Type*}

/-- The parameter set `Θ₀` of the source: the rows of `π` and the laws of `θ` have total mass
`1` (`Param.IsStochastic`), `θ` satisfies the identifiability conditions (i)–(iii)
(`Param.Identifiable`), and all coordinates of `θ` are positive (`Param.Pos`). -/
def InThetaZero [Fintype α] (θ : Param α) : Prop :=
  θ.IsStochastic ∧ θ.Identifiable ∧ θ.Pos

/-- **The law of the observed process.** For random steps `e`, random letter sequences `x`, `y`
on `(Ω, P)` and a parameter `θ`: for every `t` and every list of columns `A` of length `t`, the
event that the first `t` steps with the letters they read form `A` is measurable, and its
probability is the joint weight `θ.toHMM.alignProb A`. -/
def IsPathLaw {Ω : Type*} [MeasurableSpace Ω] (θ : Param α) (P : Measure Ω)
    (e : Ω → ℕ → PairState) (x y : Ω → ℕ → α) : Prop :=
  ∀ (t : ℕ) (A : Alignment α), A.length = t →
    MeasurableSet {ω | pathAlignment (e ω) (x ω) (y ω) t = A} ∧
      P.real {ω | pathAlignment (e ω) (x ω) (y ω) t = A} = θ.toHMM.alignProb A

/-- A family `β ↦ θb β` of parameters whose coordinates `π s t`, `f a`, `g b`, `h a b` and
`h̃ (a, b | c, d)` are continuous functions of `β`. -/
structure ContinuousParam {B : Type*} [TopologicalSpace B] (θb : B → Param α) : Prop where
  /-- Each transition coordinate is continuous. -/
  trans : ∀ s t, Continuous fun β => (θb β).trans s t
  /-- Each coordinate of `f` is continuous. -/
  f : ∀ a, Continuous fun β => (θb β).f a
  /-- Each coordinate of `g` is continuous. -/
  g : ∀ b, Continuous fun β => (θb β).g b
  /-- Each coordinate of `h` is continuous. -/
  h : ∀ a b, Continuous fun β => (θb β).h a b
  /-- Each coordinate of `h̃` is continuous. -/
  hCtx : ∀ a b c d, Continuous fun β => (θb β).hCtx a b c d

/-- **Convergence of the normalized criterion** (Arribas-Gil and Matias 2011, Theorem, part i). Let
`α` be finite, `P` a probability measure, `θ₀` and `θ` parameters in `Θ₀` (`InThetaZero`), and let
the random steps `e` and letter sequences `x`, `y` have the law of `θ₀` (`IsPathLaw θ₀ P e x y`).
Write `w_t(θ)` for `θ.pathCriterion (e ω) (x ω) (y ω) t` and `E` for the expectation under `P`. Then
there is `w : ℝ` such that each `w_t(θ)` is integrable, the normalized expectations `t⁻¹ E w_t(θ)`
converge to `w`, `t⁻¹ w_t(θ)` converges to `w` almost surely, and `E |t⁻¹ w_t(θ) - w|` tends to `0`.

Source: A. Arribas-Gil and C. Matias, arXiv:1107.2798 (2011), Section 3, Theorem, part i). -/
public theorem_wanted tendsto_pathCriterion_div [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {θ₀ θ : Param α} (h₀ : InThetaZero θ₀)
    (hθ : InThetaZero θ) {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α}
    (hlaw : IsPathLaw θ₀ P e x y) :
    ∃ w : ℝ, (∀ t, Integrable (fun ω => θ.pathCriterion (e ω) (x ω) (y ω) t) P) ∧
      Tendsto (fun t : ℕ => (∫ ω, θ.pathCriterion (e ω) (x ω) (y ω) t ∂P) / t) atTop (𝓝 w) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℕ => θ.pathCriterion (e ω) (x ω) (y ω) t / t) atTop (𝓝 w)) ∧
      Tendsto (fun t : ℕ => ∫⁻ ω, ENNReal.ofReal |θ.pathCriterion (e ω) (x ω) (y ω) t / t - w| ∂P)
        atTop (𝓝 0)

/-- **The limit is largest at the true parameter** (Arribas-Gil and Matias 2011, Theorem, part ii).
Let `α` be finite, `P` a probability measure, `θ₀` and `θ` parameters in `Θ₀` (`InThetaZero`), and
let `e`, `x`, `y` have the law of `θ₀` (`IsPathLaw θ₀ P e x y`). Write `w_t(θ)` for
`θ.pathCriterion (e ω) (x ω) (y ω) t` and `E` for the expectation under `P`. Then the normalized
expectations `t⁻¹ E w_t(θ)` and `t⁻¹ E w_t(θ₀)` converge to limits `w` and `w₀` with `w ≤ w₀`, and
`w < w₀` when (A) `θ.meanStep ≠ c • θ₀.meanStep` for every `c > 0` (the mean steps `E_θ(ε₁)`,
`E_θ₀(ε₁)`, `Param.meanStep`), or (B) both `θ₀` and `θ` satisfy the marginal conditions
(`Param.HasMarginals`) and `θ.f ≠ θ₀.f` or `θ.g ≠ θ₀.g`.

Source: A. Arribas-Gil and C. Matias, arXiv:1107.2798 (2011), Section 3, Theorem, part ii). -/
public theorem_wanted limit_le_limit_true [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {θ₀ θ : Param α} (h₀ : InThetaZero θ₀)
    (hθ : InThetaZero θ) {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α}
    (hlaw : IsPathLaw θ₀ P e x y) :
    ∃ w w₀ : ℝ,
      Tendsto (fun t : ℕ => (∫ ω, θ.pathCriterion (e ω) (x ω) (y ω) t ∂P) / t) atTop (𝓝 w) ∧
      Tendsto (fun t : ℕ => (∫ ω, θ₀.pathCriterion (e ω) (x ω) (y ω) t ∂P) / t) atTop (𝓝 w₀) ∧
      w ≤ w₀ ∧
      ((∀ c : ℝ, 0 < c → θ.meanStep ≠ c • θ₀.meanStep) ∨
          (θ₀.HasMarginals ∧ θ.HasMarginals ∧ (θ.f ≠ θ₀.f ∨ θ.g ≠ θ₀.g)) → w < w₀)

/-- **Consistency of the maximum-criterion estimator** (Arribas-Gil and Matias 2011, Corollary, part
i). Let `α` be finite, `P` a probability measure, `θ₀ ∈ Θ₀` (`InThetaZero`), and let `e`, `x`, `y`
have the law of `θ₀` (`IsPathLaw θ₀ P e x y`). Let `θb : B → Param α` be a continuous
parametrization (`ContinuousParam`) into parameters whose rows of `π` and laws have total mass `1`
(`Param.IsStochastic`) and that satisfy (i)–(iii), let `δ > 0` with `B_δ = {β | (θb β).Ge δ}`
compact, let `β₀ ∈ B_δ` with `θb β₀ = θ₀`, let `W β` be the limit of
`t⁻¹ ∫ (θb β).pathCriterion (e ω) (x ω) (y ω) t ∂P` for every `β ∈ B_δ`, and assume that
`W β < W β₀` for every `β ∈ B_δ` other than `β₀`. Let `est xs ys ∈ B_δ` maximize
`β ↦ (θb β).criterion xs ys` over `B_δ`, for all sequences `xs`, `ys`. Then almost surely the
estimates `est` of the two rows of `pathAlignment (e ω) (x ω) (y ω) t` converge to `β₀` as `t` tends
to infinity.

Source: A. Arribas-Gil and C. Matias, arXiv:1107.2798 (2011), Section 3, Corollary, part i). The
compactness of `B_δ` is a hypothesis here. -/
public theorem_wanted tendsto_estimator [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {θ₀ : Param α} (h₀ : InThetaZero θ₀)
    {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α} (hlaw : IsPathLaw θ₀ P e x y)
    {B : Type*} [TopologicalSpace B] (θb : B → Param α) (hθb : ContinuousParam θb)
    (hΘ : ∀ β, (θb β).IsStochastic ∧ (θb β).Identifiable) {δ : ℝ} (hδ : 0 < δ)
    (hcomp : IsCompact {β | (θb β).Ge δ}) {β₀ : B} (hβ₀ : θb β₀ = θ₀) (hβ₀δ : (θb β₀).Ge δ)
    (W : B → ℝ)
    (hW : ∀ β, (θb β).Ge δ →
      Tendsto (fun t : ℕ => (∫ ω, (θb β).pathCriterion (e ω) (x ω) (y ω) t ∂P) / t) atTop
        (𝓝 (W β)))
    (huniq : ∀ β, (θb β).Ge δ → β ≠ β₀ → W β < W β₀) (est : List α → List α → B)
    (hest : ∀ xs ys, (θb (est xs ys)).Ge δ ∧
      ∀ β, (θb β).Ge δ → (θb β).criterion xs ys ≤ (θb (est xs ys)).criterion xs ys) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => est ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.fst)
      ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.snd)) atTop (𝓝 β₀)

/-- **Concentration of the posterior** (Arribas-Gil and Matias 2011, Corollary, part ii). Let `α` be
finite, `P` a probability measure, `θ₀ ∈ Θ₀` (`InThetaZero`), and let `e`, `x`, `y` have the law of
`θ₀` (`IsPathLaw θ₀ P e x y`). Let `θb : B → Param α` be a continuous parametrization
(`ContinuousParam`) into parameters whose rows of `π` and laws have total mass `1`
(`Param.IsStochastic`) and that satisfy (i)–(iii), with `B` carrying a measurable structure
containing the open sets. Let `δ > 0` with `B_δ = {β | (θb β).Ge δ}` compact, let `β₀ ∈ B_δ` with
`θb β₀ = θ₀`, let `W β` be the limit of `t⁻¹ ∫ (θb β).pathCriterion (e ω) (x ω) (y ω) t ∂P` for
every `β ∈ B_δ`, and assume that `W β < W β₀` for every `β ∈ B_δ` other than `β₀`. Let `ν` be a
probability measure on `B` with `ν (B_δᶜ) = 0` that gives positive mass to every neighbourhood of
`β₀`. Then almost surely, for every bounded continuous `m : B → ℝ`, the posterior mean
`∫ m Q dν / ∫ Q dν` of `m` converges to `m β₀`, where `Q β = (θb β).toHMM.likelihood` of the two
rows of `pathAlignment (e ω) (x ω) (y ω) t`; that is, the posterior laws converge weakly to the
point mass at `β₀`.

Source: A. Arribas-Gil and C. Matias, arXiv:1107.2798 (2011), Section 3, Corollary, part ii). The
compactness of `B_δ` is a hypothesis here. -/
public theorem_wanted tendsto_posterior [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {θ₀ : Param α} (h₀ : InThetaZero θ₀)
    {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α} (hlaw : IsPathLaw θ₀ P e x y)
    {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
    (θb : B → Param α) (hθb : ContinuousParam θb)
    (hΘ : ∀ β, (θb β).IsStochastic ∧ (θb β).Identifiable) {δ : ℝ} (hδ : 0 < δ)
    (hcomp : IsCompact {β | (θb β).Ge δ}) {β₀ : B} (hβ₀ : θb β₀ = θ₀) (hβ₀δ : (θb β₀).Ge δ)
    (W : B → ℝ)
    (hW : ∀ β, (θb β).Ge δ →
      Tendsto (fun t : ℕ => (∫ ω, (θb β).pathCriterion (e ω) (x ω) (y ω) t ∂P) / t) atTop
        (𝓝 (W β)))
    (huniq : ∀ β, (θb β).Ge δ → β ≠ β₀ → W β < W β₀) (ν : Measure B) [IsProbabilityMeasure ν]
    (hν : ν {β | ¬ (θb β).Ge δ} = 0) (hνpos : ∀ U ∈ 𝓝 β₀, 0 < ν U) :
    ∀ᵐ ω ∂P, ∀ m : BoundedContinuousFunction B ℝ, Tendsto (fun t : ℕ =>
      (∫ β, m β * (θb β).toHMM.likelihood
          ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.fst)
          ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.snd) ∂ν) /
        ∫ β, (θb β).toHMM.likelihood ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.fst)
          ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.snd) ∂ν) atTop (𝓝 (m β₀))

end WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted
