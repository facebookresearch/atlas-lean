/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.GameTheory.FairDivision.Indivisible

/-! # Approximation ratio for the Nash social welfare objective -/

namespace MathlibExt.GameTheory.FairDivision.Indivisible

@[expose] public section

/-- **Nash social welfare for additive valuations.** For $n>0$ agents and finitely many goods,
raise the product of the sums of the item values in the agents' respective bundles to the
real power $1/n$.
For nonnegative item values this is the geometric mean of the agents' bundle values.

Source: E. Lee, *APX-hardness of maximizing Nash social welfare with indivisible items*,
arXiv:1507.01159v1, §1 (additive objective). -/
noncomputable def nashSocialWelfare {ι γ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype γ] [DecidableEq ι] (v : ι → γ → ℝ) (A : γ → ι) : ℝ :=
  Real.rpow (nashWelfare v A) (1 / (Fintype.card ι : ℝ))

/-- **Nash social welfare for bundle valuations.** For $n>0$ agents, finitely many goods,
and bundles $X_i$ partitioning the goods, raise the product of the values $v_i(X_i)$ to
the real power $1/n$.
For nonnegative values this is the geometric mean of the agents' bundle values.

Source: W. Li and J. Vondrák, *A constant-factor approximation algorithm for Nash Social Welfare
with submodular valuations*, arXiv:2103.10536v2, §2 (bundle objective). -/
noncomputable def bundleNashSocialWelfare {ι γ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype γ] [DecidableEq ι] (v : ι → Finset γ → ℝ) (A : γ → ι) : ℝ :=
  Real.rpow (∏ i, v i (bundle A i)) (1 / (Fintype.card ι : ℝ))

/-- **Approximation ratio for maximum Nash social welfare.** Fix a finite nonempty set of
agents and a finite, possibly empty set of goods. In the additive model, an algorithm has
factor $ρ$ exactly when $ρ ≥ 1$ and, for every profile of nonnegative item values, $ρ$ times
the geometric-mean welfare of its output is at least the welfare of every complete allocation.
In the bundle model the same condition ranges over all nonnegative monotone bundle valuations;
the algorithm is given the functions $S ↦ v_i(S)$. Neither predicate bounds time or queries.

The additive objective is that of E. Lee, *APX-hardness of maximizing Nash social welfare
with indivisible items*, arXiv:1507.01159v1, §1; for the bundle objective see W. Li and
J. Vondrák, *A constant-factor approximation algorithm for Nash Social Welfare with submodular
valuations*, arXiv:2103.10536v2, §2. -/
def nashSocialWelfareApproximationRatio (ι γ : Type*)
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
              ρ * bundleNashSocialWelfare v (algorithm v)) } :=
  ⟨(_, _), fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end

end MathlibExt.GameTheory.FairDivision.Indivisible
