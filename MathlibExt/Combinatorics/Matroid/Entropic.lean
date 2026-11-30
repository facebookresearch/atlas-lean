/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import MathlibExt.InformationTheory.FiniteEntropy

/-! # Entropic matroids -/

@[expose] public section

open scoped ENNReal NNReal

namespace Matroid

/-- **Entropic matroid.** The rank function of a finite matroid `M` is entropic if there is a
single joint law `p` of countably valued variables indexed by `M.E`, and one positive real
scale `λ`, such that `M.eRk S = λ * H(X_S)` for every `S ⊆ M.E`, including `∅`.

Each countable coordinate alphabet can be relabeled in `ℕ` without affecting entropy. The law
of the subtuple `X_S` is the pushforward of `p` along restriction to `S`. Its Shannon entropy
in bits is the sum of the masses times their `InformationTheory.surprisal`; this is the usual
`InformationTheory.shannonEntropy` for finite alphabets, but the sum here is in `ℝ≥0∞` so
that divergence gives `∞`. Zero masses contribute zero.

Source: L. Kühne and G. Yashfe, *On entropic and almost multilinear representability of matroids*,
[arXiv:2206.03465v3](https://arxiv.org/abs/2206.03465v3), §2.2 and Definition 2.3. -/
def IsEntropic {α : Type*} (M : Matroid α) [M.Finite] : Prop :=
  ∃ (p : PMF (M.E → ℕ)) (c : ℝ≥0), 0 < c ∧
    ∀ (S : Set α) (hS : S ⊆ M.E),
      let q := p.map (fun x (e : S) ↦ x ⟨e, hS e.property⟩)
      (M.eRk S : ℝ≥0∞) = (c : ℝ≥0∞) * (∑' x, q x * InformationTheory.surprisal (q x))

end Matroid
