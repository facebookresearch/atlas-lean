/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation

/-!
# Totally blocked sets of feasible binary evaluations

A society takes a position, `0` or `1`, on each of `m` issues, and a set `X ⊆ {0, 1}^m` lists the
feasible evaluations. Following Dokow and Holzman, this module defines when `X` is non-degenerate
(`IsNonDegenerate`), when a partial evaluation on a set `K` of issues is feasible
(`IsFeasibleEval`), the minimally infeasible partial evaluations (`IsMIPE`), the graph `G_X` of the
positions they link (`mipeGraph`), and the totally blocked sets (`IsTotallyBlocked`), for which
`G_X` is strongly connected.

## Main definitions

* `IsNonDegenerate`, `IsFeasibleEval`, `IsMIPE`, `mipeGraph`, `IsTotallyBlocked`.

## Main results

* `isFeasibleEval_empty_iff`: the evaluation of no issue is feasible exactly when `X` is not empty.
* `IsMIPE.two_le_card`: for a non-degenerate `X` and at least one issue, a minimally infeasible
  partial evaluation involves at least two issues.
* `mipeGraph_adj_iff`: the arcs of `G_X` obey the law of contrapositives.

## Implementation notes

Issues are `Fin m` and positions `Fin 2`, so that `1 - v` is the position other than `v`. A
`K`-evaluation is a function on the issues of `K`, and the vertex `u_j` of `G_X` is the pair
`(u, j)`. Strong connectivity is stated with the reflexive transitive closure of the arc relation.
The definitions make sense for every `m` and every `X`: with no issues there are no vertices, and
every `X` is totally blocked; with `X` empty, the evaluation of no issue is the only minimally
infeasible partial evaluation, and `G_X` has no arcs.

## References

* E. Dokow and R. Holzman, "Aggregation of binary evaluations", Journal of Economic Theory
  145(2) (2010), 495–511, Section 2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.BinaryAggregation

variable {m : ℕ}

/-- **Non-degenerate set of feasible evaluations.** A set $X \subseteq \{0, 1\}^m$ of feasible
evaluations of $m$ issues is non-degenerate if for every issue $j$ and every position
$u \in \{0, 1\}$ some $x \in X$ has $x_j = u$.

Source: introduced here, for the non-degenerate sets of E. Dokow and R. Holzman, "Aggregation of
binary evaluations", Journal of Economic Theory 145(2) (2010), 495–511, Section 2, p. 499, which are
defined there for a non-empty set $X$ of evaluations of a non-empty set of $m$ issues (p. 498). -/
def IsNonDegenerate (X : Set (Fin m → Fin 2)) : Prop :=
  ∀ (j : Fin m) (u : Fin 2), ∃ x ∈ X, x j = u

/-- **Feasible partial evaluation.** For a set $X \subseteq \{0, 1\}^m$ of feasible evaluations of
$m$ issues and a set $K$ of issues, a $K$-evaluation $x \in \{0, 1\}^K$ is feasible if it is the
restriction to $K$ of some element of $X$.

Source: introduced here, for the feasible $K$-evaluations of E. Dokow and R. Holzman,
"Aggregation of binary evaluations", Journal of Economic Theory 145(2) (2010), 495–511, Section 2,
p. 498, which are defined there for a non-empty set $X$ of evaluations of a non-empty set of $m$
issues (p. 498). -/
def IsFeasibleEval (X : Set (Fin m → Fin 2)) (K : Finset (Fin m)) (x : K → Fin 2) : Prop :=
  ∃ y ∈ X, ∀ j : K, y j = x j

/-- **Minimally infeasible partial evaluation.** For a set $X \subseteq \{0, 1\}^m$ of feasible
evaluations of $m$ issues, a minimally infeasible partial evaluation (MIPE) is a $K$-evaluation
$x \in \{0, 1\}^K$, for a set $K$ of issues, that is not feasible while its restriction to every
proper subset of $K$ is feasible.

Source: introduced here, for the minimally infeasible partial evaluations of E. Dokow and
R. Holzman, "Aggregation of binary evaluations", Journal of Economic Theory 145(2) (2010), 495–511,
Section 2, p. 499, which are defined there for a non-degenerate non-empty set $X$ of evaluations of
a non-empty set of $m$ issues (pp. 498–499). -/
def IsMIPE (X : Set (Fin m → Fin 2)) (K : Finset (Fin m)) (x : K → Fin 2) : Prop :=
  ¬IsFeasibleEval X K x ∧
    ∀ (K' : Finset (Fin m)) (h : K' ⊂ K), IsFeasibleEval X K' fun j => x ⟨j, h.subset j.2⟩

/-- **The graph of minimally infeasible partial evaluations.** For a set
$X \subseteq \{0, 1\}^m$ of feasible evaluations of $m$ issues, the graph $G_X$ has the $2m$
vertices $u_j$, for the positions $u \in \{0, 1\}$ and the issues $j$, read "position $u$ on issue
$j$", and an arc $u_k \to v_\ell$ exactly when $k \ne \ell$ and some minimally infeasible partial
evaluation $x \in \{0, 1\}^K$ has $\{k, \ell\} \subseteq K$, $x_k = u$ and $x_\ell = 1 - v$.

Source: introduced here, for the graph $G_X$ of E. Dokow and R. Holzman, "Aggregation of binary
evaluations", Journal of Economic Theory 145(2) (2010), 495–511, Section 2, p. 499, which is defined
there for a non-degenerate non-empty set $X$ of evaluations of a non-empty set of $m$ issues
(pp. 498–499). -/
def mipeGraph (X : Set (Fin m → Fin 2)) : Digraph (Fin 2 × Fin m) where
  Adj a b := a.2 ≠ b.2 ∧ ∃ (K : Finset (Fin m)) (x : K → Fin 2) (ha : a.2 ∈ K) (hb : b.2 ∈ K),
    IsMIPE X K x ∧ x ⟨a.2, ha⟩ = a.1 ∧ x ⟨b.2, hb⟩ = 1 - b.1

/-- **Totally blocked set of feasible evaluations.** A set $X \subseteq \{0, 1\}^m$ of feasible
evaluations of $m$ issues is totally blocked if it is non-degenerate and its graph $G_X$ is strongly
connected: there is a directed path from every vertex to every other vertex, including from $u_k$
to $v_k$ for $u \ne v$.

Source: introduced here, for the totally blocked sets of E. Dokow and R. Holzman, "Aggregation of
binary evaluations", Journal of Economic Theory 145(2) (2010), 495–511, Section 2, p. 499, a notion
they credit to Nehring and Puppe, which are defined there for a non-degenerate non-empty set $X$ of
evaluations of a non-empty set of $m$ issues (pp. 498–499). -/
def IsTotallyBlocked (X : Set (Fin m → Fin 2)) : Prop :=
  IsNonDegenerate X ∧ ∀ a b, Relation.ReflTransGen (mipeGraph X).Adj a b

/-! ### Decidability -/

instance (X : Set (Fin m → Fin 2)) [DecidablePred (· ∈ X)] (K : Finset (Fin m))
    (x : K → Fin 2) : Decidable (IsFeasibleEval X K x) := by
  unfold IsFeasibleEval
  infer_instance

instance (X : Set (Fin m → Fin 2)) [DecidablePred (· ∈ X)] (K : Finset (Fin m))
    (x : K → Fin 2) : Decidable (IsMIPE X K x) := by
  unfold IsMIPE
  infer_instance

instance (X : Set (Fin m → Fin 2)) [DecidablePred (· ∈ X)] : DecidableRel (mipeGraph X).Adj :=
  fun _ _ => by
    unfold mipeGraph
    infer_instance

instance (X : Set (Fin m → Fin 2)) [DecidablePred (· ∈ X)] : Decidable (IsNonDegenerate X) := by
  unfold IsNonDegenerate
  infer_instance

/-! ### Basic properties -/

-- The `∅`-evaluation is feasible exactly when `X` is not empty.
theorem isFeasibleEval_empty_iff (X : Set (Fin m → Fin 2)) (x : (∅ : Finset (Fin m)) → Fin 2) :
    IsFeasibleEval X ∅ x ↔ X.Nonempty :=
  ⟨fun ⟨y, hy, _⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, hy, fun j => absurd j.2 (Finset.notMem_empty _)⟩⟩

-- A non-degenerate `X` with at least one issue makes every `K`-evaluation with at most one issue
-- feasible, so each of its minimally infeasible partial evaluations has at least two issues.
theorem IsMIPE.two_le_card [NeZero m] {X : Set (Fin m → Fin 2)} (hX : IsNonDegenerate X)
    {K : Finset (Fin m)} {x : K → Fin 2} (h : IsMIPE X K x) : 2 ≤ K.card := by
  by_contra hK
  push Not at hK
  apply h.1
  rcases Nat.lt_succ_iff.mp hK |>.lt_or_eq with h0 | h1
  · obtain rfl : K = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
    obtain ⟨y, hy, -⟩ := hX 0 0
    exact (isFeasibleEval_empty_iff X x).mpr ⟨y, hy⟩
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨y, hy, hyk⟩ := hX k (x ⟨k, Finset.mem_singleton_self k⟩)
    refine ⟨y, hy, fun j => ?_⟩
    obtain ⟨j, hj⟩ := j
    obtain rfl := Finset.mem_singleton.mp hj
    exact hyk

-- The arcs obey the law of contrapositives: `u_k → v_ℓ` exactly when `(1 - v)_ℓ → (1 - u)_k`.
theorem mipeGraph_adj_iff {X : Set (Fin m → Fin 2)} (u v : Fin 2) (k ℓ : Fin m) :
    (mipeGraph X).Adj (u, k) (v, ℓ) ↔ (mipeGraph X).Adj (1 - v, ℓ) (1 - u, k) := by
  have h1 : ∀ w : Fin 2, 1 - (1 - w) = w := by decide
  have key : ∀ (u v : Fin 2) (k ℓ : Fin m),
      (mipeGraph X).Adj (u, k) (v, ℓ) → (mipeGraph X).Adj (1 - v, ℓ) (1 - u, k) := by
    rintro u v k ℓ ⟨hkl, K, x, hk, hl, hx, hxk, hxl⟩
    exact ⟨Ne.symm hkl, K, x, hl, hk, hx, hxl, by rw [hxk, h1]⟩
  refine ⟨key u v k ℓ, fun h => ?_⟩
  have := key _ _ _ _ h
  rwa [h1, h1] at this

end MathlibExt.GameTheory.SocialChoice.BinaryAggregation
