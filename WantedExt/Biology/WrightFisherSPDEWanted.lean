/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Weak well-posedness of the Wright–Fisher SPDE with irregular drift

The one-dimensional Wright–Fisher stochastic heat equation for an allele frequency field
`uₜ(x) ∈ [0, 1]`: the drift is a power series with a possible jump at `1`, and the noise
is space-time white noise scaled by `√(u (1 - u))`. For `f ∈ C(ℝ, [0, 1])` and a drift with
`b(0) ≥ 0 ≥ b(1)` satisfying a radius condition on its coefficients, a `[0, 1]`-valued
continuous weak (mild) solution exists and its law on path space is unique.
-/

@[expose] public section

namespace WantedExt.Biology.WrightFisherSPDEWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The one-dimensional heat kernel `p_t(x) = exp(-x ^ 2 / (2t)) / √(2πt)`, with junk value `0` at
`t = 0` where the kernel is singular. The mild equation only sees it for `s < t`, where it agrees
with the paper's formula (at and beyond the diagonal the totalized value is `0`, so the integrands
vanish there). Barnes, Mytnik and Sun (Probab. Theory Related Fields 194, 2026, eq. (1.6)) define
`p_t(x) = e^{-x²/(2t)} / √(2πt)` for `t > 0`. -/
noncomputable def heatKernel (t x : ℝ) : ℝ :=
  if t = 0 then 0 else Real.exp (-x ^ 2 / (2 * t)) / Real.sqrt (2 * Real.pi * t)

/-- The Wright–Fisher noise coefficient `σ(z) = √(z (1 - z))`. -/
noncomputable def wfNoise (z : ℝ) : ℝ := Real.sqrt (z * (1 - z))

/-- The power-series part `∑ k, b k * z ^ k` of the drift. The sum is totalized to `0` when it does
not converge; the theorem assumes `Summable b`, under which this is the paper's series on `[0, 1]`.
Barnes, Mytnik and Sun (Probab. Theory Related Fields 194, 2026, eq. (1.2)) use it for `z ∈ [0, 1]`.
-/
noncomputable def driftSeries (b : ℕ → ℝ) (z : ℝ) : ℝ := ∑' k, b k * z ^ k

/-- The drift `b(z) = ∑ k, b k * z ^ k + binf * 𝟙_{1}(z)` on `[0, 1]`, where `binf` is
the coefficient `b∞` (the possible jump at `1`). -/
noncomputable def drift (b : ℕ → ℝ) (binf z : ℝ) : ℝ :=
  driftSeries b z + binf * (if z = 1 then 1 else 0)

/-- The finite-`k` weight `R ^ (k - 1)` in the radius condition: `R⁻¹` at `k = 0`. -/
noncomputable def clzWeightFin (R : ℝ) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then ENNReal.ofReal R⁻¹ else ENNReal.ofReal (R ^ (k - 1))

/-- The radius-condition sum `∑_{k ∈ N̄, k ≠ 1} |b k| * R ^ (k - 1)`, valued in `[0, ∞]`.
The `k = ∞` term is `|binf|` at `R = 1` and `∞` (when `binf ≠ 0`) at `R > 1`: the limit of
the finite weights. Hence when `binf ≠ 0` the sum is finite only for `R = 1`, as the
paper's proof uses (its `R = 1` case gives `μ + b₁ ≤ 0`, while for `R > 1` one has
`b∞ = 0`). -/
noncomputable def clzSum (b : ℕ → ℝ) (binf R : ℝ) : ℝ≥0∞ :=
  (∑' k : { k : ℕ // k ≠ 1 }, ENNReal.ofReal |b ↑k| * clzWeightFin R ↑k)
    + ENNReal.ofReal |binf| * (if R = 1 then 1 else ⊤)

/-- The paper's radius condition: the sum `clzSum` converges in `[0, ∞]` and `b 1 ≤ -(its value)`.
Finiteness is stated explicitly since `ENNReal.toReal ⊤ = 0`. Barnes, Mytnik and Sun (Probab. Theory
Related Fields 194, 2026, eq. (1.3)) ask for it for some `R ≥ 1`. -/
def satisfiesRadiusCondition (b : ℕ → ℝ) (binf R : ℝ) : Prop :=
  clzSum b binf R ≠ ⊤ ∧ b 1 ≤ -(clzSum b binf R).toReal

/-- A space-time set is admissible if it is Borel with finite volume. -/
def IsAdmissible (A : Set (ℝ × ℝ)) : Prop := MeasurableSet A ∧ volume A < ⊤

/-- Space-time white noise on `ℝ × ℝ` (all times), adapted to a filtration: a centered
Gaussian family indexed by admissible sets with covariance `E[W(A) W(B)] = |A ∩ B|`, where each
`W(A)` with `A ⊆ (-∞, t] × ℝ` is `Fₜ`-measurable, and each `W(A)` with
`A ⊆ (t, ∞) × ℝ` is independent of `Fₜ` (Walsh's martingale-measure property, so that
elementary integrands cannot anticipate the noise; the Itô isometry follows, deferred). The
joint Gaussian law together with the covariance pins every finite-dimensional
distribution (independence over disjoint sets follows; deferred). -/
def IsWhiteNoise {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (W : Set (ℝ × ℝ) → Ω → ℝ) : Prop :=
  (∀ A, IsAdmissible A → Measurable (W A)) ∧
    IsGaussianProcess (fun I : { A : Set (ℝ × ℝ) // IsAdmissible A } => W I.val) P ∧
    (∀ A, IsAdmissible A → MemLp (W A) 2 P) ∧
    (∀ A, IsAdmissible A → ∫ ω, W A ω ∂P = 0) ∧
    (∀ A B, IsAdmissible A →
      IsAdmissible B →
        Integrable (fun ω => W A ω * W B ω) P ∧
          ∫ ω, W A ω * W B ω ∂P = (volume (A ∩ B)).toReal) ∧
    (∀ t : ℝ≥0, ∀ A, IsAdmissible A →
      A ⊆ Set.Iic (t : ℝ) ×ˢ Set.univ → @StronglyMeasurable Ω ℝ _ (F.seq t) (W A)) ∧
    ∀ t : ℝ≥0, ∀ A, IsAdmissible A →
      A ⊆ Set.Ioi (t : ℝ) ×ˢ Set.univ →
        Indep (MeasurableSpace.comap (W A) inferInstance) (F.seq t) P

/-- An elementary predictable integrand: a formal finite sum of terms
`a j * 𝟙_{(s j, t j] × B j}`, where each coefficient `a j` is bounded and
`F_{s j}`-measurable and each spatial set `B j` is Borel with finite volume. -/
structure WalshElementary {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) where
  /-- The number of terms. -/
  n : ℕ
  /-- The left time endpoints. -/
  start : Fin n → ℝ≥0
  /-- The right time endpoints. -/
  stop : Fin n → ℝ≥0
  /-- The endpoints are ordered (empty intervals contribute nothing). -/
  le : ∀ j, start j ≤ stop j
  /-- The spatial sets. -/
  spatial : Fin n → Set ℝ
  /-- Each spatial set is Borel. -/
  spatialMeas : ∀ j, MeasurableSet (spatial j)
  /-- Each spatial set has finite volume. -/
  spatialFin : ∀ j, volume (spatial j) < ⊤
  /-- The random coefficients. -/
  coeff : Fin n → Ω → ℝ
  /-- Each coefficient is measurable with respect to its left endpoint's σ-algebra. -/
  coeffMeas : ∀ j, @StronglyMeasurable Ω ℝ _ (F.seq (start j)) (coeff j)
  /-- Each coefficient is bounded. -/
  coeffBdd : ∀ j, ∃ C, ∀ ω, |coeff j ω| ≤ C

/-- For an elementary integrand `E = ∑ j, a j 1_{(s j, t j] × B j}`, the function
`(s, y, ω) ↦ ∑ j, a j(ω) 1_{(s j, t j] × B j}(s, y)`. -/
noncomputable def WalshElementary.toProcess {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} (E : WalshElementary F) : ℝ × ℝ → Ω → ℝ := fun p ω =>
  ∑ j : Fin E.n, E.coeff j ω *
    Set.indicator (Set.Ioc (E.start j : ℝ) (E.stop j : ℝ) ×ˢ E.spatial j)
      (fun _ => 1) p

/-- The Walsh integral of an elementary integrand:
`∑ j, a j * W((s j, t j] × B j)`. -/
noncomputable def WalshElementary.integral {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} (E : WalshElementary F)
    (W : Set (ℝ × ℝ) → Ω → ℝ) : Ω → ℝ := fun ω =>
  ∑ j : Fin E.n,
    E.coeff j ω * W (Set.Ioc (E.start j : ℝ) (E.stop j : ℝ) ×ˢ E.spatial j) ω

/-- The Walsh stochastic integral: `Z` is the integral of `H` against `W` if `Z` is the
`L²(P)` limit of the elementary integrals along a sequence of elementary integrands
converging to `H` in `L²(P ⊗ Leb)` on time-space. Both limits measure the full
two-sided squared error: the square sits inside `ENNReal.ofReal`, which is exact on
nonnegative arguments. This characterizes the integral (limits in `L²` are unique; the
Itô isometry for elementary integrands shows every such limit agrees with the isometry
extension; both deferred). -/
def IsWalshIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (W : Set (ℝ × ℝ) → Ω → ℝ)
    (H : ℝ × ℝ → Ω → ℝ) (Z : Ω → ℝ) : Prop :=
  ∃ E : ℕ → WalshElementary F,
    Tendsto (fun n => ∫⁻ ω, ∫⁻ p,
        ENNReal.ofReal (((E n).toProcess p ω - H p ω) ^ 2) ∂volume ∂P) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫⁻ ω,
        ENNReal.ofReal (((E n).integral W ω - Z ω) ^ 2) ∂P) atTop (𝓝 0)

/-- The deterministic heat-flow term `∫ p_t(x - y) f(y) dy` of the mild equation. The
Bochner integral is totalized to `0` when the integrand is not integrable; for a
`[0, 1]`-valued continuous `f` the integrand is bounded continuous (deferred). -/
noncomputable def heatFlow (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y, heatKernel t (x - y) * f y ∂volume

/-- The drift term `∫∫_{(0, t] × ℝ} p_{t-s}(x - y) b(u_s(y)) ds dy` of the mild equation
at fixed `ω`. Times `s` index `u` through `Real.toNNReal`, which is faithful on the
`(0, t]` range of the integral. The Bochner integral is totalized to `0` when the
integrand is not integrable. -/
noncomputable def driftTerm {Ω : Type*} (b : ℕ → ℝ) (binf : ℝ)
    (u : ℝ≥0 → ℝ → Ω → ℝ) (t : ℝ≥0) (x : ℝ) (ω : Ω) : ℝ :=
  ∫ p in Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ Set.univ,
    heatKernel ((t : ℝ) - p.1) (x - p.2) * drift b binf (u p.1.toNNReal p.2 ω) ∂volume

/-- The noise integrand `(s, y, ω) ↦ p_{t-s}(x - y) σ(u_s(y))` for the mild equation at
`(t, x)`, vanishing outside `(0, t] × ℝ` like the elementary integrands it is
approximated by (the heat kernel alone does not vanish for `s ≤ 0`). -/
noncomputable def noiseIntegrand {Ω : Type*}
    (u : ℝ≥0 → ℝ → Ω → ℝ) (t : ℝ≥0) (x : ℝ) : ℝ × ℝ → Ω → ℝ := fun p ω =>
  Set.indicator (Set.Ioc (0 : ℝ) (t : ℝ)) (fun _ => 1) p.1 *
    (heatKernel ((t : ℝ) - p.1) (x - p.2) * wfNoise (u p.1.toNNReal p.2 ω))

/-- The data of a candidate solution: a measurable space carrying a measure, a
filtration, a random field, and a set-indexed noise. `IsMildSolution` constrains this
data. -/
structure WFSPDESolution where
  /-- The sample space. -/
  Ω : Type*
  /-- Its measurable structure. -/
  mΩ : MeasurableSpace Ω
  /-- The probability law (a probability measure by `IsMildSolution`). -/
  P : @Measure Ω mΩ
  /-- The filtration. -/
  F : Filtration ℝ≥0 mΩ
  /-- The random field. -/
  u : ℝ≥0 → ℝ → Ω → ℝ
  /-- The set-indexed noise. -/
  W : Set (ℝ × ℝ) → Ω → ℝ

/-- The path of a solution at `ω`, as an element of `C([0, ∞), C(ℝ, [0, 1]))`. -/
noncomputable def solutionPath {Ω : Type*}
    (u : ℝ≥0 → ℝ → Ω → ℝ)
    (hcont : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u p.1 p.2 ω)
    (hmem : ∀ t x ω, u t x ω ∈ Set.Icc (0 : ℝ) 1) :
    Ω → C(ℝ≥0, C(ℝ, Set.Icc (0 : ℝ) 1)) := fun ω =>
  let J : C(ℝ≥0 × ℝ, Set.Icc (0 : ℝ) 1) :=
    { toFun := fun p => ⟨u p.1 p.2 ω, hmem p.1 p.2 ω⟩
      continuous_toFun := (hcont ω).subtype_mk _ }
  J.curry

/-- The law of a solution on path space `C([0, ∞), C(ℝ, [0, 1]))` with its Borel
σ-algebra. -/
noncomputable def solutionLaw {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (u : ℝ≥0 → ℝ → Ω → ℝ)
    (hcont : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u p.1 p.2 ω)
    (hmem : ∀ t x ω, u t x ω ∈ Set.Icc (0 : ℝ) 1) :
    @Measure C(ℝ≥0, C(ℝ, Set.Icc (0 : ℝ) 1)) (borel _) :=
  letI := borel C(ℝ≥0, C(ℝ, Set.Icc (0 : ℝ) 1))
  P.map (solutionPath u hcont hmem)

/-- A mild solution of the Wright–Fisher SPDE: a filtered probability space carrying an
adapted `[0, 1]`-valued continuous random field `u` with `u₀ = f` and an adapted
space-time white noise `W`, satisfying the mild equation almost surely for every
`(t, x) ∈ (0, ∞) × ℝ`. The path-measurability conjunct, automatic for adapted continuous
processes (deferred), is included so the law on path space is well-defined. -/
def IsMildSolution (b : ℕ → ℝ) (binf : ℝ) (f : ℝ → ℝ) (S : WFSPDESolution) : Prop :=
  letI := S.mΩ
  IsProbabilityMeasure S.P ∧
  IsWhiteNoise S.F S.P S.W ∧
  Adapted S.F (fun t ω x => S.u t x ω) ∧
  (∀ ω, Continuous fun p : ℝ≥0 × ℝ => S.u p.1 p.2 ω) ∧
  (∀ t x ω, S.u t x ω ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ x, ∀ᵐ ω ∂S.P, S.u 0 x ω = f x) ∧
  (∀ hcont : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => S.u p.1 p.2 ω,
    ∀ hmem : ∀ t x ω, S.u t x ω ∈ Set.Icc (0 : ℝ) 1,
    @Measurable _ _ S.mΩ (borel C(ℝ≥0, C(ℝ, Set.Icc (0 : ℝ) 1)))
      (solutionPath S.u hcont hmem)) ∧
  ∀ t : ℝ≥0, ∀ x : ℝ, 0 < (t : ℝ) →
    ∃ Z : S.Ω → ℝ, IsWalshIntegral S.F S.P S.W (noiseIntegrand S.u t x) Z ∧
      ∀ᵐ ω ∂S.P, S.u t x ω = heatFlow f ↑t x + driftTerm b binf S.u t x ω + Z ω

/-- **Weak well-posedness of the Wright–Fisher SPDE with irregular drift.** Let
`f ∈ C(ℝ, [0, 1])` and let the drift `b(z) = ∑ k, b k * z ^ k + binf * 𝟙_{1}(z)` satisfy
`b(0) ≥ 0 ≥ b(1)` with a summable coefficient series (so `b(1)` is finite). If there is
`R ≥ 1` with `b 1 ≤ -∑_{k ∈ N̄, k ≠ 1} |b k| * R ^ (k - 1)`, then a `[0, 1]`-valued
continuous mild solution exists, and any two such solutions (on possibly different
probability spaces) induce the same law on `C([0, ∞), C(ℝ, [0, 1]))`.

Source: Clayton Barnes, Leonid Mytnik and Zhenyao Sun, "Wright–Fisher stochastic heat
equations with irregular drifts", Probab. Theory Related Fields 194 (2026), 1711–1786,
https://doi.org/10.1007/s00440-025-01398-1. Numbering follows the arXiv version,
arXiv:2402.11160 (2024): Theorem 1.1, Theorem 1.4 and Proposition 2.2,
https://doi.org/10.48550/arXiv.2402.11160. -/
theorem_wanted weaklyWellPosed_wrightFisherSPDE
    (b : ℕ → ℝ) (binf : ℝ) (f : ℝ → ℝ)
    (hf : Continuous f)
    (hfmem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hsum : Summable b)
    (hboundary : 0 ≤ drift b binf 0 ∧ drift b binf 1 ≤ 0)
    (hradius : ∃ R : ℝ, 1 ≤ R ∧ satisfiesRadiusCondition b binf R) :
    (∃ S : WFSPDESolution, IsMildSolution b binf f S) ∧
    ∀ S₁ S₂ : WFSPDESolution,
      IsMildSolution b binf f S₁ → IsMildSolution b binf f S₂ →
      ∀ (hcont₁ : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => S₁.u p.1 p.2 ω)
        (hmem₁ : ∀ t x ω, S₁.u t x ω ∈ Set.Icc (0 : ℝ) 1)
        (hcont₂ : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => S₂.u p.1 p.2 ω)
        (hmem₂ : ∀ t x ω, S₂.u t x ω ∈ Set.Icc (0 : ℝ) 1),
        @solutionLaw S₁.Ω S₁.mΩ S₁.P S₁.u hcont₁ hmem₁ =
          @solutionLaw S₂.Ω S₂.mΩ S₂.P S₂.u hcont₂ hmem₂

end WantedExt.Biology.WrightFisherSPDEWanted
