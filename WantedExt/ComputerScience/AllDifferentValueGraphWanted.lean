/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.BipartiteMatching
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Function

public section

namespace Cslib.Constraints.AllDifferent

open Cslib.Algorithms.Lean.BipartiteMatching

/-- An assignment respects every domain and gives distinct variables distinct values. -/
def Allowed {p b : ℕ} (D : Fin p → Finset (Fin b)) (d : Fin p → Fin b) : Prop :=
  (∀ i, d i ∈ D i) ∧ Function.Injective d

/-- The adjacency lists of the value graph, with separate variable and value classes. -/
noncomputable def valueGraph {p b : ℕ} (D : Fin p → Finset (Fin b)) :
    Fin p → List (Fin b) :=
  fun i => (D i).toList

/-- The edge set sending each variable to its assigned value. -/
def assignmentEdges {p b : ℕ} (d : Fin p → Fin b) : Finset (Fin p × Fin b) :=
  Finset.univ.image fun i => (i, d i)

/-- Every variable is incident to an edge of the given set. -/
def CoversVariables {p b : ℕ} (M : Finset (Fin p × Fin b)) : Prop :=
  ∀ i, ∃ a, (i, a) ∈ M

/-- A matching whose cardinality is at least that of every matching of the same graph. -/
def IsMaximumMatching {p b : ℕ} (adj : Fin p → List (Fin b))
    (M : Finset (Fin p × Fin b)) : Prop :=
  IsMatching adj M ∧ ∀ N, IsMatching adj N → N.card ≤ M.card

/-- A matching covering every vertex in both classes. -/
def IsPerfectMatching {p b : ℕ} (adj : Fin p → List (Fin b))
    (M : Finset (Fin p × Fin b)) : Prop :=
  IsMatching adj M ∧ CoversVariables M ∧ ∀ a, ∃ i, (i, a) ∈ M

/-- **ALLDIFFERENT and its value graph.** The `p ≥ 1` distinct variables are indexed by
`Fin p`; their finite domains lie in the fixed finite value set `Fin b`. The graph uses
disjoint copies of these two classes. Values absent from every domain are allowed and are
isolated vertices. Injective domain-respecting assignments correspond bijectively, by their
edge sets, to matchings covering all variables. Such matchings have `p` edges and are maximum;
an assignment exists exactly when a maximum matching has `p` edges, and an empty domain
precludes an assignment. Every finite bipartite graph is realized by its neighbourhood domains
after indexing its classes; when the two classes have equal size, covering matchings are
exactly perfect matchings.

Sources: J.-C. Régin, "A filtering algorithm for constraints of difference in CSPs",
AAAI-94 (1994), pp. 362–367, Definitions 2, 4, 5 and the proof of Theorem 1, pp. 363–364;
W.-J. van Hoeve and I. Katriel, "Global constraints", Handbook of Constraint Programming
(2006), chapter 6, doi:10.1016/S1574-6526(06)80010-6, author-copy §§7.2.3 and 7.3.1,
Definitions 1, 7, Theorem 4 and Corollary 5; C. Bessiere, G. Katsirelos, N. Narodytska and
T. Walsh, "Circuit complexity and decompositions of global constraints", IJCAI 2009,
pp. 412–417, proof of Corollary 4 (arXiv:0905.3757v1). -/
theorem_wanted allDifferent_valueGraph {p b : ℕ} (positive : 1 ≤ p)
    (D : Fin p → Finset (Fin b)) :
    (∀ d, Allowed D d ↔
      (∀ i, d i ∈ D i) ∧ (∀ u v, u ≠ v → d u ≠ d v)) ∧
    (∀ i a, a ∈ valueGraph D i ↔ a ∈ D i) ∧
    Set.BijOn assignmentEdges {d | Allowed D d}
      {M | IsMatching (valueGraph D) M ∧ CoversVariables M} ∧
    (∀ M, IsMatching (valueGraph D) M → M.card ≤ p) ∧
    (∀ M, IsMatching (valueGraph D) M → CoversVariables M →
      M.card = p ∧ IsMaximumMatching (valueGraph D) M) ∧
    ((∃ d, Allowed D d) ↔
      ∃ M, IsMaximumMatching (valueGraph D) M ∧ M.card = p) ∧
    ((∃ i, D i = ∅) → ¬ ∃ d, Allowed D d) ∧
    (∀ (l r : ℕ) (adj : Fin l → List (Fin r)) (i : Fin l) (a : Fin r),
      a ∈ valueGraph (fun j => (adj j).toFinset) i ↔ a ∈ adj i) ∧
    (b = p → ∀ M,
      (IsMatching (valueGraph D) M ∧ CoversVariables M) ↔
        IsPerfectMatching (valueGraph D) M)

end Cslib.Constraints.AllDifferent
