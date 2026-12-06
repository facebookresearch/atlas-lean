/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationOperator
public import MathlibExt.Analysis.FunctionalAnalysis.KreinRutman
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Final size equation for trait-structured epidemics

Hosts carry a static trait in a Borel subset `Ω ⊆ ℝⁿ` with its Borel `σ`-algebra and the
Euclidean distance, distributed according to a probability measure `Φ` in a population of size
`N`. With `k₀(x, ξ)` the bounded integrated infectivity from trait `ξ` to trait `x`, the
next-generation operator in terms of fractions is
`(K₀ψ)(x) = N∫ k₀(x, ξ)ψ(ξ)Φ(dξ)`, and `R₀` is its spectral radius
(`generationGrowth`). The attack-rate profile `y = 1 - s(∞)` satisfies the final size equation
`y = F(y)` with `F(y)(x) = 1 - e^{-(K₀y)(x)}`.

The main result (Bootsma, Chan, Diekmann and Inaba): if `R₀ < 1` only the trivial solution
exists; under (H2) every nontrivial solution is strictly positive; if `Ω` is compact and
(H1), (H2) hold there is at most one nontrivial solution; if moreover `R₀ > 1` there is exactly
one, bounded away from `0` and `1`.

Sources: M. Bootsma, D. Chan, O. Diekmann and H. Inaba, "The effect of host population
heterogeneity on epidemic outbreaks", Mathematics in Applied Sciences and Engineering 5 (2024),
1–35, https://doi.org/10.5206/mase/16718; numbering as in arXiv:2308.06593v2, Section 2
(renewal equation), Section 3 (next-generation operator and `R₀`), Section 5, Lemma 5.1,
Theorem 5.2, Lemma 5.3, Theorems 5.4 and 5.5.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.TraitStructuredFinalSizeWanted

open MeasureTheory
open WantedExt.Biology.Epidemiology.NextGenerationOperatorWanted

/-- Trait-structured epidemic model data: a trait space `Ω` (a Borel subset of `ℝⁿ` with its
Borel `σ`-algebra and Euclidean metric, witnessed by an isometric embedding with Borel image),
a probability measure `Φ`, a population size `N`, an integrated infectivity kernel `k₀`, and a
next-generation operator `K₀` on `L¹(Φ)`. The source works on the space `𝒴` of bounded
measurable functions with the supremum norm and takes `R₀` as the spectral radius there; since
`k₀` is bounded, the kernel operator factors through `L∞(Φ)`, so that spectral radius equals
the Gelfand radius `generationGrowth K₀` on `L¹(Φ)` formalized here (the nonzero spectra of `AB`
and `BA` agree). -/
structure TraitModel (Ω : Type*) [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] where
  /-- Ambient trait dimension: traits embed isometrically into `ℝⁿ`. -/
  n : ℕ
  /-- Isometric embedding of traits into `ℝⁿ` (Euclidean distance). -/
  embed : Ω → EuclideanSpace ℝ (Fin n)
  /-- Trait distribution (a probability measure). -/
  Φ : Measure Ω
  /-- Population size. -/
  N : ℝ
  /-- Integrated infectivity `k₀(x, ξ) = ∫ A(τ, x, ξ)dτ`. -/
  k0 : Ω → Ω → ℝ
  /-- Next-generation operator `(K₀ψ)(x) = N∫ k₀(x, ξ)ψ(ξ)Φ(dξ)`. -/
  K0 : Lp ℝ 1 Φ →L[ℝ] Lp ℝ 1 Φ

namespace TraitModel

/-- Standing hypotheses: the embedding is an isometry with Borel image, `Φ` is a probability
measure, `N > 0`, `k₀` is nonnegative, bounded and jointly measurable, and `K₀` acts by the
kernel. The joint measurability and boundedness of `k₀` are the source's standing regularity
(Section 2): with a bounded kernel they make the iterated kernels agree with the powers of `K₀`
by Fubini, and are needed for the integrals below. -/
structure Admissible {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (M : TraitModel Ω) : Prop where
  /-- The trait metric is the Euclidean distance via `embed`. -/
  hembed : Isometry M.embed
  /-- The trait image is a Borel subset of `ℝⁿ` (the page's trait domain). -/
  hembed_range : MeasurableSet (Set.range M.embed)
  /-- `Φ` is a probability measure (hence `Ω` is nonempty). -/
  hΦ : IsProbabilityMeasure M.Φ
  /-- Positive population size. -/
  hN : 0 < M.N
  /-- Nonnegative infectivity. -/
  hk0_nonneg : ∀ x ξ, 0 ≤ M.k0 x ξ
  /-- Bounded integrated infectivity (source Section 3). -/
  hk0_bdd : ∃ C, ∀ x ξ, |M.k0 x ξ| ≤ C
  /-- Joint measurability of the kernel (the source's standing regularity). -/
  hk0_meas : Measurable (Function.uncurry M.k0)
  /-- `K₀` acts by `(K₀ψ)(x) = N∫ k₀(x, ξ)ψ(ξ)Φ(dξ)` almost everywhere. -/
  hK0 : ∀ ψ : Lp ℝ 1 M.Φ, ((M.K0 ψ : Lp ℝ 1 M.Φ) : Ω → ℝ) =ᵐ[M.Φ]
    fun x => M.N * ∫ ξ, M.k0 x ξ * ψ ξ ∂M.Φ

/-- **Final size operator.** `F(y)(x) = 1 - e^{-(K₀y)(x)}` with
`(K₀y)(x) = N∫ k₀(x, ξ)y(ξ)Φ(dξ)`, the right-hand side of the final size equation. -/
noncomputable def finalSizeOp {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (M : TraitModel Ω) (y : Ω → ℝ) (x : Ω) : ℝ :=
  1 - Real.exp (-(M.N * ∫ ξ, M.k0 x ξ * y ξ ∂M.Φ))

/-- **Final size solutions.** A measurable nonnegative attack-rate profile `y` with `y = F(y)`
pointwise, where `y = 1 - s(∞)` for the susceptible fraction `s` of the renewal equation. -/
def IsFinalSizeSolution {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (M : TraitModel Ω) (y : Ω → ℝ) : Prop :=
  Measurable y ∧ (∀ x, 0 ≤ y x) ∧ (∀ x, y x = M.finalSizeOp y x)

/-- **Hypothesis (H1).** `L¹(Φ)`-equicontinuity of the kernel in its first argument:
`x ↦ k₀(x, ·)` is uniformly continuous into `L¹(Φ)` for the trait metric. -/
def HasEquicontinuousKernel {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (M : TraitModel Ω) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x1 x2 : Ω, dist x1 x2 < δ →
    ∫ ξ, |M.k0 x1 ξ - M.k0 x2 ξ| ∂M.Φ < ε

/-- **Iterated kernels.** `iterKernel 0 = k₀` and
`iterKernel (n+1) x ξ = ∫ k₀(x, η) (iterKernel n η ξ) Φ(dη)`. This is `0`-indexed:
`iterKernel n` is the source's `k^{n+1}`. -/
noncomputable def iterKernel {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (M : TraitModel Ω) (n : ℕ) : Ω → Ω → ℝ :=
  Nat.rec (motive := fun _ => Ω → Ω → ℝ) M.k0
    (fun _ k_prev x ξ => ∫ η, M.k0 x η * k_prev η ξ ∂M.Φ) n

/-- **Hypothesis (H2).** Some iterated kernel is uniformly positive: `inf_{x,ξ} kⁿ > 0` for all
`n ≥ m`. -/
def HasUniformlyPositiveIterate {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (M : TraitModel Ω) : Prop :=
  ∃ m, ∀ n, m ≤ n → ∃ c, 0 < c ∧ ∀ x ξ, c ≤ M.iterKernel n x ξ

end TraitModel

open TraitModel

/-- **Final size equation for trait-structured epidemics** (Bootsma, Chan, Diekmann and Inaba).
With `R₀ = generationGrowth K₀` the Gelfand radius of the next-generation operator on `L¹(Φ)`
(which equals the source's spectral radius on bounded measurable functions with the supremum
norm; see `TraitModel`):

1. `F` is order preserving on bounded measurable real profiles (the bounds ensure the kernel
   integrals are integrable).
2. Every nonnegative solution satisfies `y < 1` pointwise.
3. (Theorem 5.2) If `R₀ < 1`, only the trivial solution `y = 0` exists.
4. (Lemma 5.3) Under (H2), every nontrivial solution is strictly positive on `Ω`.
5. (Theorem 5.4) If `Ω` is compact and (H1), (H2) hold, there is at most one nontrivial solution.
6. (Theorem 5.5) If `Ω` is compact, (H1), (H2) hold and `R₀ > 1`, there is exactly one
   nontrivial solution, bounded away from `0` and `1`.

The background renewal equation for `s(t, x)` and the infectivity `A(τ, x, ξ)` are not
formalized: the statement takes the integrated kernel `k₀` as primitive. Joint measurability
and boundedness of `k₀`, and boundedness of the profiles in item 1, are the source's standing
regularity (Section 2), ensuring the kernel integrals are well defined. `IsProbabilityMeasure`
forces `Ω` nonempty.

Source: M. Bootsma, D. Chan, O. Diekmann and H. Inaba, "The effect of host population
heterogeneity on epidemic outbreaks", Mathematics in Applied Sciences and Engineering 5 (2024),
1–35, https://doi.org/10.5206/mase/16718; arXiv:2308.06593v2, Lemma 5.1 (items 1–2),
Theorem 5.2 (item 3), Lemma 5.3 (item 4), Theorems 5.4 and 5.5 (items 5–6). -/
theorem_wanted trait_structured_final_size {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (M : TraitModel Ω) (hM : M.Admissible) :
    (∀ y1 y2 : Ω → ℝ, Measurable y1 → Measurable y2 →
      (∃ C1, ∀ x, |y1 x| ≤ C1) → (∃ C2, ∀ x, |y2 x| ≤ C2) →
      (∀ x, y1 x ≤ y2 x) → ∀ x, M.finalSizeOp y1 x ≤ M.finalSizeOp y2 x) ∧
    (∀ y, M.IsFinalSizeSolution y → ∀ x, y x < 1) ∧
    (generationGrowth M.K0 < 1 → ∀ y, M.IsFinalSizeSolution y → y = 0) ∧
    (M.HasUniformlyPositiveIterate →
      ∀ y, M.IsFinalSizeSolution y → y ≠ 0 → ∀ x, 0 < y x) ∧
    (CompactSpace Ω → M.HasEquicontinuousKernel → M.HasUniformlyPositiveIterate →
      ∀ y1 y2, M.IsFinalSizeSolution y1 → y1 ≠ 0 →
        M.IsFinalSizeSolution y2 → y2 ≠ 0 → y1 = y2) ∧
    (CompactSpace Ω → M.HasEquicontinuousKernel → M.HasUniformlyPositiveIterate →
      1 < generationGrowth M.K0 →
      (∃! y, M.IsFinalSizeSolution y ∧ y ≠ 0) ∧
      ∀ y, M.IsFinalSizeSolution y → y ≠ 0 →
        ∃ ε, 0 < ε ∧ ∀ x, ε ≤ y x ∧ y x ≤ 1 - ε)

end WantedExt.Biology.Epidemiology.TraitStructuredFinalSizeWanted
