/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # No bounded-size obstructions for eight-state perfect phylogeny -/

@[expose] public section

namespace WantedExt.Biology.PerfectPhylogenyObstructionsWanted

/-- A character is a partition of the finite taxon set into nonempty, unlabelled parts. -/
abbrev Character (m : ℕ) := Finpartition (Finset.univ : Finset (Fin m))

/-- Every character in the collection has at most `r` nonempty states. -/
def HasStateBound {m : ℕ} (r : ℕ) (C : Finset (Character m)) : Prop :=
  ∀ χ ∈ C, χ.parts.card ≤ r

/-- Display via a partition of the vertices into connected classes, whose intersections
with the labelled taxa are precisely the parts of the character. -/
def Displays {m v : ℕ} (T : SimpleGraph (Fin v)) (label : Fin m ↪ Fin v)
    (χ : Character m) : Prop :=
  ∃ state : Fin v → χ.parts, ∀ S : χ.parts,
    (T.induce {w | state w = S}).Connected ∧
      ∀ x : Fin m, state (label x) = S ↔ x ∈ S.val

/-- One finite unrooted tree displays every character. The taxon labelling is injective
and covers exactly the leaves. Leaves have degree at most one, including the singleton-tree
convention; in a tree with at least two vertices they have degree exactly one. -/
def Compatible {m : ℕ} (C : Finset (Character m)) : Prop :=
  ∃ v : ℕ, ∃ T : SimpleGraph (Fin v), ∃ label : Fin m ↪ Fin v,
    T.IsTree ∧
      (∀ w : Fin v, (T.neighborSet w).ncard ≤ 1 ↔ ∃ x : Fin m, label x = w) ∧
      ∀ χ ∈ C, Displays T label χ

/-- A uniform bound on the number of characters needed to test compatibility, over all
finite taxon sets and all collections of characters with at most `r` states each. -/
def LocalObstructionBound (r t : ℕ) : Prop :=
  ∀ m : ℕ, ∀ C : Finset (Character m), HasStateBound r C →
    (Compatible C ↔ ∀ D ⊆ C, D.card ≤ t → Compatible D)

/-- For every integer `t`, there is an incompatible collection of eight-state characters
all of whose subcollections of size at most `t` are compatible. Concretely, for every even
`n ≥ 4`, there is a collection on `2 * n` taxa with exactly `2 * n - 4` characters that is
incompatible, but deleting any single character leaves a compatible collection.
Consequently there is no uniform local-obstruction bound for eight-state characters,
nor for characters with at most `r` states for any `r ≥ 8`.

Taxa are enumerated by `Fin m`, so arbitrary finite sets are represented up to relabelling.
Characters are actual partitions, independent of state names. The integer comparison of
subcollection cardinalities also covers negative `t`, for which the local condition is vacuous.
Display uses the source's equivalent connected-vertex-class formulation.

Source: L. van Iersel, M. Jones and S. Kelk, "A third strike against perfect phylogeny",
Systematic Biology 68(5) (2019), 814–827, https://doi.org/10.1093/sysbio/syz009:
Conjecture 1.1, Definition 2.4 with Lemmas A.22 and A.29 (n = 4 in "Example for Eight
Taxa"), Theorem A.30; arXiv:1804.07232v2 (2019), Conjecture 1, Definition 4, Lemmas 22
and 29, Theorem 30, https://doi.org/10.48550/arXiv.1804.07232. -/
public theorem_wanted no_bounded_size_obstructions :
    (∀ t : ℤ, ∃ m : ℕ, ∃ C : Finset (Character m),
      HasStateBound 8 C ∧ ¬ Compatible C ∧
        ∀ D ⊆ C, (D.card : ℤ) ≤ t → Compatible D) ∧
    (∀ n : ℕ, Even n → 4 ≤ n → ∃ C : Finset (Character (2 * n)),
      C.card = 2 * n - 4 ∧ HasStateBound 8 C ∧ ¬ Compatible C ∧
        ∀ χ ∈ C, Compatible (C.erase χ)) ∧
    (¬ ∃ t : ℕ, LocalObstructionBound 8 t) ∧
    (∀ r : ℕ, 8 ≤ r → ¬ ∃ t : ℕ, LocalObstructionBound r t)

end WantedExt.Biology.PerfectPhylogenyObstructionsWanted
