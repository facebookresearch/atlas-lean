/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FairDivision.Indivisible

/-!
# Weighted envy-freeness up to one good

Weighted envy predicates and their agreement with EF1 for equal positive entitlements.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-- Weighted envy-freeness for additive valuations: entitlements are strictly positive,
and each agent values its own bundle per unit entitlement at least as much as any other
agent's bundle per unit entitlement. -/
def IsWEF {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (w : ι → ℝ) (A : γ → ι) : Prop :=
  (∀ i, 0 < w i) ∧
    ∀ i j, bundleValue v i (bundle A j) / w j ≤ value v A i / w i

/-- Weighted envy-freeness up to one good for additive valuations: entitlements are strictly
positive, and for every nonempty compared bundle, removing some good from that bundle
eliminates weighted envy. Both bundle values use the comparing agent's valuation. -/
def IsWEF1 {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (w : ι → ℝ) (A : γ → ι) : Prop :=
  (∀ i, 0 < w i) ∧
    ∀ i j, (bundle A j).Nonempty →
      ∃ g ∈ bundle A j,
        bundleValue v i ((bundle A j).erase g) / w j ≤ value v A i / w i

/-- For finite agents and finite indivisible goods with additive, nonnegative real valuations,
weighted envy-freeness up to one good coincides with envy-freeness up to one good when all
entitlements are equal and strictly positive. The common entitlement need not be one.
An allocation assigns each good to exactly one agent.

Source: M. Chakraborty, A. Igarashi, W. Suksompong and Y. Zick,
*Weighted Envy-Freeness in Indivisible Item Allocation*, ACM Transactions on Economics and
Computation 9(3) (2021); AAMAS 2020; arXiv:1909.10502. -/
theorem_wanted isWEF1_iff_isEF1_of_equal_entitlements
    {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (w : ι → ℝ) (A : γ → ι)
    (hv : ∀ i g, 0 ≤ v i g) (hw : ∀ i, 0 < w i)
    (h_equal : ∀ i j, w i = w j) :
    IsWEF1 v w A ↔ IsEF1 v A

end MathlibExt.GameTheory.FairDivision.Indivisible
