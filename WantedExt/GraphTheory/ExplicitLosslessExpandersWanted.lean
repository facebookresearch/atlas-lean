/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Basic
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Explicit constant-degree one-sided lossless expanders

The two vertex sets are disjoint by construction: the adjacency table has rows indexed by
left vertices and columns indexed by right vertices. A generated graph is represented by the two
side sizes and the rectangular Boolean table, using the existing bitstring encoding of products
and lists. The generator takes the total vertex count in unary, so polynomial time is measured
in the number of vertices, not its binary length or the graph's ordinal in the family.
-/

namespace WantedExt.GraphTheory.ExplicitLosslessExpanders

open MetaMathlibExt

private abbrev GraphData := ℕ × ℕ × List (List Bool)

private def graphData {l r : ℕ} (adj : Fin l → Fin r → Bool) : GraphData :=
  (l, r, List.ofFn fun i => List.ofFn (adj i))

open Classical in
private def IsLossless {l r : ℕ} (adj : Fin l → Fin r → Bool) (D : ℕ) (μ ε : ℝ) : Prop :=
  (∀ i : Fin l, (Finset.univ.filter fun j : Fin r => adj i j = true).card = D) ∧
    ∀ S : Finset (Fin l), (S.card : ℝ) ≤ μ * (l : ℝ) →
      (1 - ε) * (D : ℝ) * (S.card : ℝ) ≤
        ((Finset.univ.filter fun j : Fin r =>
          ∃ i ∈ S, adj i j = true).card : ℝ)

/-- For any positive open interval of right-to-left size ratios and any `ε > 0`, there are
fixed positive left degree `D` and cutoff proportion `μ` and a polynomial-time generator.
At unbounded total sizes `n`, its output represents a bipartite graph of that size, with ratio
in the interval and at least `(1 - ε) D |S|` distinct right neighbors for every left set `S`
with `|S| ≤ μ |L|`. The generator need not produce a family member at unsupported sizes.

Source: Louis Golowich, [*New Explicit Constant-Degree Lossless
Expanders*](https://arxiv.org/abs/2306.07551v2), Theorem 2 and Definitions 1 and 4. -/
public theorem_wanted explicitConstantDegreeLosslessExpanders :
    ∀ β₁ β₂ ε : ℝ, 0 < β₁ → β₁ < β₂ → 0 < ε →
      ∃ D : ℕ, 0 < D ∧ ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧
        ∃ gen : ℕ → GraphData,
          ComplexityTheory.IsPolyTimeWithEncoding Computability.unaryEncodingNat
            (BitstringEncoding.toEncoding (α := GraphData)) gen ∧
          ∀ N : ℕ, ∃ n ≥ N, ∃ l r : ℕ, 0 < l ∧ 0 < r ∧ l + r = n ∧
            (r : ℝ) / (l : ℝ) ∈ Set.Ioo β₁ β₂ ∧
            ∃ adj : Fin l → Fin r → Bool, gen n = graphData adj ∧ IsLossless adj D μ ε

end WantedExt.GraphTheory.ExplicitLosslessExpanders
