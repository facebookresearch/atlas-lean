/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Set.Restrict
public import MathlibExt.InformationTheory.FiniteEntropy

/-!
# Entropic matroids

`Matroid.IsEntropic` expresses the rank of a finite matroid as a positive multiple of the
joint entropy of one family of discrete random variables, as in Kühne and Yashfe,
[Definition 2.3](https://arxiv.org/abs/2206.03465v3).
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Matroid

/-- **Entropic matroid.** A finite matroid `M` is entropic if there is a single joint law `p`
of countably valued variables indexed by `M.E` and a positive real scale `c` such that
`M.eRk S = c * H(X_S)` for every `S ⊆ M.E`, including `∅`.

Finiteness is part of the predicate. The scale distinguishes entropic matroids from the
source's unscaled notion of an entropic polymatroid. Each countable alphabet can be relabeled
in `ℕ`. The law of `X_S` is the pushforward of `p` along `Set.domRestrict₂`. Its Shannon
entropy in bits sums the masses times their `InformationTheory.surprisal`, agreeing with
`InformationTheory.shannonEntropy` for finite alphabets. Here the sum is in `ℝ≥0∞` so
that divergence gives `∞`. Zero masses contribute zero. -/
def IsEntropic {α : Type*} (M : Matroid α) : Prop :=
  M.Finite ∧ ∃ (p : PMF (M.E → ℕ)) (c : ℝ≥0), 0 < c ∧
    ∀ (S : Set α) (hS : S ⊆ M.E),
      let q := p.map (Set.domRestrict₂ (π := fun _ ↦ ℕ) hS)
      (M.eRk S : ℝ≥0∞) = (c : ℝ≥0∞) * (∑' x, q x * InformationTheory.surprisal (q x))

end Matroid
