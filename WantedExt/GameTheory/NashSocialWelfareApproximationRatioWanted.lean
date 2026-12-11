/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.GameTheory.FairDivision.Indivisible

/-! # Approximation ratio for the Nash social welfare objective -/

namespace MathlibExt.GameTheory.FairDivision.Indivisible

@[expose] public section

/-- Nash social welfare for additive valuations, as the geometric mean of bundle values. -/
noncomputable def nashSocialWelfare {ι γ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype γ] [DecidableEq ι] (v : ι → γ → ℝ) (A : γ → ι) : ℝ :=
  Real.rpow (nashWelfare v A) (1 / (Fintype.card ι : ℝ))

/-- Nash social welfare for bundle valuations, as the geometric mean of bundle values. -/
noncomputable def bundleNashSocialWelfare {ι γ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype γ] [DecidableEq ι] (v : ι → Finset γ → ℝ) (A : γ → ι) : ℝ :=
  Real.rpow (∏ i, v i (bundle A i)) (1 / (Fintype.card ι : ℝ))

/-- **Approximation ratio for maximum Nash social welfare.** Construct the additive and
monotone bundle-valuation approximation predicates, characterized by the two equivalences
below. For `ρ ≥ 1`, every admissible valuation instance must yield a complete allocation
whose geometric-mean welfare, multiplied by `ρ`, dominates that of every complete allocation.
The agent type is nonempty so the geometric-mean exponent is defined; goods may be empty,
and valuations may be zero. The bundle algorithm receives the value-query functions
`S ↦ v i S`; no running-time or query-count bound is imposed.

Sources: ATLAS, *Approximation ratio for the Nash social welfare objective*;
Richard Cole and Vasilis Gkatzelis, *Approximating the Nash Social Welfare with Indivisible
Items*, STOC 2015; SIAM Journal on Computing 47(3) (2018);
Euiwoong Lee, *APX-hardness of maximizing Nash social welfare with indivisible items*,
Information Processing Letters 122 (2017). -/
public def_wanted nashSocialWelfareApproximationRatio (ι γ : Type*)
    [Fintype ι] [Nonempty ι] [Fintype γ] [DecidableEq ι] :
    { predicates :
        ((((ι → γ → ℝ) → γ → ι) → ℝ → Prop) ×
          (((ι → Finset γ → ℝ) → γ → ι) → ℝ → Prop)) //
      (∀ (algorithm : (ι → γ → ℝ) → γ → ι) (ρ : ℝ),
        predicates.1 algorithm ρ ↔
          1 ≤ ρ ∧ ∀ (v : ι → γ → ℝ), (∀ i g, 0 ≤ v i g) →
            ∀ (Y : γ → ι), nashSocialWelfare v Y ≤
              ρ * nashSocialWelfare v (algorithm v)) ∧
      (∀ (algorithm : (ι → Finset γ → ℝ) → γ → ι) (ρ : ℝ),
        predicates.2 algorithm ρ ↔
          1 ≤ ρ ∧ ∀ (v : ι → Finset γ → ℝ),
            (∀ i, Monotone (v i)) → (∀ i S, 0 ≤ v i S) →
            ∀ (Y : γ → ι), bundleNashSocialWelfare v Y ≤
              ρ * bundleNashSocialWelfare v (algorithm v)) }

end

end MathlibExt.GameTheory.FairDivision.Indivisible
