/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card

/-!
# Alkane trees and alkyl radicals

Carbon skeletons of alkanes `CₙH₂ₙ₊₂` as unlabeled trees of maximum degree `4`, alkyl radicals as
rooted trees whose root has at most `3` children and whose other vertices have at most `3`
children, their counts up to isomorphism, and the coefficient sequence of `A(xᵏ)`.

## Main definitions

* `expandSeq`: the coefficient sequence of `A(xᵏ)`.
* `alkaneTreeCount`: isomorphism classes of alkane trees with `n` carbons.
* `alkylRadicalCount`: alkyl radicals with `n` carbons up to rooted isomorphism, `1` for `n = 0`.

## References

G. Pólya and R. C. Read, *Combinatorial Enumeration of Groups, Graphs, and Chemical Compounds*,
Springer, 1987, https://doi.org/10.1007/978-1-4612-4664-0.
-/

@[expose] public section

namespace Domains.Chemistry.EnumerationTopology

/-- `expandSeq k a` is the coefficient sequence of `A(x ^ k)` when `a` is the coefficient
sequence of `A(x)`, for `k ≥ 1`: its `n`-th entry is `a (n / k)` if `k ∣ n` and `0` otherwise. -/
def expandSeq (k : ℕ) (a : ℕ → ℚ) (n : ℕ) : ℚ := if k ∣ n then a (n / k) else 0

/-- Carbon skeletons of alkanes with `n` carbons: trees on `Fin n` in which every vertex has
degree at most `4` (hydrogens implicit; stereoisomers not distinguished). -/
abbrev AlkaneTree (n : ℕ) : Type :=
  {G : SimpleGraph (Fin n) // G.IsTree ∧ ∀ v, (G.neighborSet v).ncard ≤ 4}

/-- `t n`: the number of isomorphism classes of alkane trees with `n` carbons (`t 0 = 0`). -/
noncomputable def alkaneTreeCount (n : ℕ) : ℕ :=
  Nat.card (Quot fun G H : AlkaneTree n => Nonempty (SimpleGraph.Iso G.1 H.1))

/-- Alkyl radicals with `n ≥ 1` carbons: rooted trees on `Fin n` whose root has at most `3`
children (degree `≤ 3`) and whose other vertices have at most `3` children (degree `≤ 4`). -/
abbrev AlkylRadical (n : ℕ) : Type :=
  {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree ∧ (p.1.neighborSet p.2).ncard ≤ 3 ∧
    ∀ v, v ≠ p.2 → (p.1.neighborSet v).ncard ≤ 4}

/-- `a n`: the number of alkyl radicals with `n` carbons up to root-preserving isomorphism, with
`a 0 = 1` for the empty radical (a hydrogen atom). -/
noncomputable def alkylRadicalCount (n : ℕ) : ℕ :=
  if n = 0 then 1 else
    Nat.card (Quot fun p q : AlkylRadical n =>
      ∃ e : SimpleGraph.Iso p.1.1 q.1.1, e p.1.2 = q.1.2)

end Domains.Chemistry.EnumerationTopology
