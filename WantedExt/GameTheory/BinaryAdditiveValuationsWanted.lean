/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import MathlibExt.GameTheory.FairDivision.Indivisible

/-!
# Binary additive valuations

Desired-good counts and the bipartite incidence representation in the existing fair-division
model.
-/

namespace MathlibExt.GameTheory.FairDivision.Indivisible

@[expose] public section

/-- An additive valuation profile is binary (dichotomous) if every singleton value is zero
or one. -/
def IsBinary {ι γ : Type*} (v : ι → γ → ℝ) : Prop :=
  ∀ i g, v i g = 0 ∨ v i g = 1

open Classical in
/-- The goods that agent `i` values at one. -/
noncomputable def desiredGoods {ι γ : Type*} [Fintype γ] (v : ι → γ → ℝ)
    (i : ι) : Finset γ :=
  Finset.univ.filter (fun g => v i g = 1)

open Classical in
/-- **Binary additive valuations and their incidence representation.** For finite agents and
goods, binary singleton valuations are nonnegative, and the existing additive `bundleValue`
equals the number of desired goods in a bundle. Under any allocation, the existing `value`
counts the desired goods received. Equivalently, the profile is represented by a unique simple
graph on agents and goods with edges only between the two sides: an agent and a good are
adjacent exactly when the good is desired, and singleton values are the edge indicators.

Sources: D. Halpern, A. D. Procaccia, A. Psomas, and N. Shah, *Fair Division with Binary
Valuations: One Rule to Rule Them All*, WINE 2020, arXiv:2007.06073; A. Darmann and J. Schauer,
*Maximizing Nash product social welfare in allocating indivisible goods*, European Journal of
Operational Research 247(2) (2015). -/
public theorem_wanted binaryAdditiveValuations_iff {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq ι] [DecidableEq γ] (v : ι → γ → ℝ) :
    IsBinary v ↔
      (∀ i g, 0 ≤ v i g) ∧
      (∀ (i : ι) (S : Finset γ),
        bundleValue v i S = ((S ∩ desiredGoods v i).card : ℝ)) ∧
      (∀ (A : γ → ι) (i : ι),
        value v A i = (((bundle A i) ∩ desiredGoods v i).card : ℝ)) ∧
      ∃! G : SimpleGraph (ι ⊕ γ),
        G ≤ completeBipartiteGraph ι γ ∧
        ∀ (i : ι) (g : γ),
          (G.Adj (Sum.inl i) (Sum.inr g) ↔ g ∈ desiredGoods v i) ∧
          v i g = if G.Adj (Sum.inl i) (Sum.inr g) then 1 else 0

end

end MathlibExt.GameTheory.FairDivision.Indivisible
