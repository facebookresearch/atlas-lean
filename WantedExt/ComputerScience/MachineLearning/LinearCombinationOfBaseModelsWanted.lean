/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.LinearCombinationOfBaseModels
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Linear combination of base models: wanted statement

The approximation error of linearly combining `K` base MDPs with feature-dependent
weights, in the source's `‖·‖₁` form, is attained at some parameter `W⋆ ∈ 𝒲₀`, and it
vanishes exactly in the realizable case `M⋆ = M(W⋆)`.

The parameter set `𝒲₀` is `combinationParams`, the laws of `M(W)` are `combinedLaw`,
and the error below is the source's `θ`: the infimum over `W ∈ 𝒲₀` of
`sup_{(s, a)} (‖P⋆(· | s, a) - P^W(· | s, a)‖₁ + ‖R⋆(· | s, a) - R^W(· | s, a)‖₁)`, where for
probability measures `‖ν₁ - ν₂‖₁ = 2 * totalVariationDist ν₁ ν₂` is twice the supremum
`sup_B |ν₁(B) - ν₂(B)|`. The source writes the infimum as a minimum over an undefined
`𝒲`; the minimum exists over `𝒲₀` for `K ≥ 1` (`NeZero K`), which the source leaves
implicit. The bound on the total reward of the episodic setting plays no role here: only
that the true and base laws are probability measures is used. The side remarks that the
weights `Wφ(s, a)` lie in `Δ_{K-1}` and that the laws of `M(W)` are probability measures
are `exists_weights_eq_mulVec` and `isProbabilityMeasure_combinedLaw`, and the special
cases `d = 1` and partition features are `image_combinedLaw_single` and `partition_feature`.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement
Learning using Linearly Combined Model Ensembles*, International Conference on Artificial
Intelligence and Statistics (AISTATS 2020), PMLR 108:2010–2020; arXiv:1910.10597v1,
Section 2 (setting and notation), Definition 2.1, Eqs. (1)–(2).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open Convexity
open MathlibExt.Probability.TotalVariationDistance

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- **Objective of a linear combination of base models in `‖·‖₁` form.** Let `P⋆` and `R⋆`
be the transition and reward laws of the true model, `P^k` and `R^k` those of the base
models, all of them probability measures, let `φ : S × A → Δ_{d-1}` be a feature map into
the probability simplex and let `W ∈ 𝒲₀`. The objective at `W` is
`sup_{(s, a)} (‖P⋆(· | s, a) - P^W(· | s, a)‖₁ + ‖R⋆(· | s, a) - R^W(· | s, a)‖₁)`, where
`P^W` and `R^W` are the laws of `M(W)` (`combinedLaw`) and `‖ν₁ - ν₂‖₁` is twice
`totalVariationDist ν₁ ν₂` for probability measures.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement
Learning using Linearly Combined Model Ensembles*, AISTATS 2020, Eqs. (1)–(2), which write
the norms as `‖·‖₁`. -/
noncomputable def combinationObjectiveL1 {S A : Type*} [MeasurableSpace S] {K d : ℕ}
    (Pstar : S × A → Measure S) (Rstar : S × A → Measure unitInterval)
    (P : Fin K → S × A → Measure S) (R : Fin K → S × A → Measure unitInterval)
    (φ : S × A → StdSimplex ℝ (Fin d))
    (hPstar : ∀ x, IsProbabilityMeasure (Pstar x))
    (hRstar : ∀ x, IsProbabilityMeasure (Rstar x))
    (hP : ∀ k x, IsProbabilityMeasure (P k x))
    (hR : ∀ k x, IsProbabilityMeasure (R k x))
    (W : Matrix (Fin K) (Fin d) ℝ) (hW : W ∈ combinationParams K d) : ℝ :=
  ⨆ x,
    haveI : IsProbabilityMeasure (Pstar x) := hPstar x
    haveI : IsProbabilityMeasure (Rstar x) := hRstar x
    haveI : IsProbabilityMeasure (combinedLaw P φ W x) :=
      isProbabilityMeasure_combinedLaw hP φ hW x
    haveI : IsProbabilityMeasure (combinedLaw R φ W x) :=
      isProbabilityMeasure_combinedLaw hR φ hW x
    2 * totalVariationDist (Pstar x) (combinedLaw P φ W x) +
      2 * totalVariationDist (Rstar x) (combinedLaw R φ W x)

/-- **Approximation error of a linear combination of base models in `‖·‖₁` form.** The
infimum over `W ∈ 𝒲₀` of `combinationObjectiveL1`, the source's
`θ = min_{W ∈ 𝒲₀} sup_{(s, a)} (‖P⋆(· | s, a) - P^W(· | s, a)‖₁ +
‖R⋆(· | s, a) - R^W(· | s, a)‖₁)`; the infimum is over the subtype `↥(combinationParams
K d)` and is `0` when `𝒲₀` is empty.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement
Learning using Linearly Combined Model Ensembles*, AISTATS 2020, Eqs. (1)–(2), which write
the infimum as a minimum over the parameter set `𝒲`. -/
noncomputable def combinationErrorL1 {S A : Type*} [MeasurableSpace S] {K d : ℕ}
    (Pstar : S × A → Measure S) (Rstar : S × A → Measure unitInterval)
    (P : Fin K → S × A → Measure S) (R : Fin K → S × A → Measure unitInterval)
    (φ : S × A → StdSimplex ℝ (Fin d))
    (hPstar : ∀ x, IsProbabilityMeasure (Pstar x))
    (hRstar : ∀ x, IsProbabilityMeasure (Rstar x))
    (hP : ∀ k x, IsProbabilityMeasure (P k x))
    (hR : ∀ k x, IsProbabilityMeasure (R k x)) : ℝ :=
  sInf (Set.range fun W : ↥(combinationParams K d) =>
    combinationObjectiveL1 Pstar Rstar P R φ hPstar hRstar hP hR W.val W.property)

/-- **Approximation error of a linear combination of base models is attained, and zero
error is realizability.** Let `M⋆` have transition laws `P⋆` and reward laws `R⋆`, let the
`K ≥ 1` base models have transition laws `P^k` and reward laws `R^k`, all of them
probability measures, and let `φ : S × A → Δ_{d-1}` be a feature map. Then the `‖·‖₁`
approximation error `combinationErrorL1` is attained at some `W⋆ ∈ 𝒲₀`, and it is `0` if
and only if the true model is realizable, `M⋆ = M(W⋆)`: `P⋆(· | s, a) = P^W⋆(· | s, a)`
and `R⋆(· | s, a) = R^W⋆(· | s, a)` for all `(s, a)`. The hypothesis `K ≥ 1` (`NeZero K`)
is left implicit by the source.

Source: A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement
Learning using Linearly Combined Model Ensembles*, AISTATS 2020, Eqs. (1)–(2) and the
sentences after them: `θ` is a minimum attained at `W⋆`, and `θ = 0` is the realizable
case `M⋆ = M(W⋆)`. -/
theorem_wanted combinationErrorL1_attained_and_zero_iff {S A : Type*} [MeasurableSpace S]
    {K d : ℕ} [NeZero K]
    (Pstar : S × A → Measure S) (Rstar : S × A → Measure unitInterval)
    (P : Fin K → S × A → Measure S) (R : Fin K → S × A → Measure unitInterval)
    (φ : S × A → StdSimplex ℝ (Fin d))
    (hPstar : ∀ x, IsProbabilityMeasure (Pstar x))
    (hRstar : ∀ x, IsProbabilityMeasure (Rstar x))
    (hP : ∀ k x, IsProbabilityMeasure (P k x))
    (hR : ∀ k x, IsProbabilityMeasure (R k x)) :
    ∃ Wstar : Matrix (Fin K) (Fin d) ℝ, ∃ hWstar : Wstar ∈ combinationParams K d,
      (∀ W (hW : W ∈ combinationParams K d),
        combinationObjectiveL1 Pstar Rstar P R φ hPstar hRstar hP hR Wstar hWstar ≤
          combinationObjectiveL1 Pstar Rstar P R φ hPstar hRstar hP hR W hW) ∧
        combinationObjectiveL1 Pstar Rstar P R φ hPstar hRstar hP hR Wstar hWstar =
          combinationErrorL1 Pstar Rstar P R φ hPstar hRstar hP hR ∧
        (combinationErrorL1 Pstar Rstar P R φ hPstar hRstar hP hR = 0 ↔
          ∀ x, Pstar x = combinedLaw P φ Wstar x ∧ Rstar x = combinedLaw R φ Wstar x)

end Cslib.Algorithms.Lean.MarkovDecision

end
