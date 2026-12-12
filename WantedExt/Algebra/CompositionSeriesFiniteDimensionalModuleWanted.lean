/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

namespace WantedExt.Algebra.CompositionSeriesFiniteDimensionalModule

/-- **Existence of a composition series for a finite-dimensional algebra module.** Let `A` be a
unital associative algebra over an algebraically closed field `K` and `V` a left `A`-module of
finite dimension over `K`. Then there is a finite chain of `A`-submodules
`0 = V₀ ⊆ V₁ ⊆ ⋯ ⊆ Vₙ = V` in which every quotient `Vᵢ / Vᵢ₋₁`, `1 ≤ i ≤ n`, is simple.
The chain is indexed by `Fin (n + 1)`, with `W 0 = ⊥`, `W (Fin.last n) = ⊤`, and consecutive
quotients taken as `A`-modules.

Source: P. Etingof et al., *Introduction to representation theory*, Student Mathematical
Library 59, §3.4, Lemma 3.4.2 and its dimension-induction proof, p. 49,
https://math.mit.edu/~etingof/reprbook.pdf. -/
public theorem_wanted exists_compositionSeries
    (K A : Type*) [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
    (V : Type*) [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower K A V]
    [Module.Finite K V] :
    ∃ (n : ℕ) (W : Fin (n + 1) → Submodule A V),
      W 0 = ⊥ ∧ W (Fin.last n) = ⊤ ∧ Monotone W ∧
        ∀ i : Fin n, IsSimpleModule A
          (↥(W i.succ) ⧸ Submodule.comap (W i.succ).subtype (W i.castSucc))

end WantedExt.Algebra.CompositionSeriesFiniteDimensionalModule
