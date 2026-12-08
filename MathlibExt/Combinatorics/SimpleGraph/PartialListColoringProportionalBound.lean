/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.ListColoring
import MathlibExt.Combinatorics.SimpleGraph.PartialListColoring

/-!
# The partial list coloring proportional bound

The Albertson–Grossman–Haas conjecture that lists of size `t` on a graph of choice number `q` always
allow a proportion of at least `t / q` of its vertices to be colored, and the statement of its
negation.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PartialListColoringProportionalBoundWanted

/-- **Partial list colorability.** Let $G$ be a simple graph and assign to each vertex $v$ a finite
list $L(v)$ of colors. A finite set $S$ of vertices is partially list-colorable from $L$ when the
subgraph of $G$ induced by $S$ has a proper coloring $c$ with $c(v) \in L(v)$ for every
$v \in S$. No colors are assigned to vertices outside $S$. -/
def IsPartialListColoring {V C : Type*} [DecidableEq C]
    (G : SimpleGraph V) (lists : V → Finset C) (S : Finset V) : Prop :=
  ∃ color : S → C, (∀ v : S, color v ∈ lists (v : V)) ∧
    (∀ v w : S, G.Adj (v : V) (w : V) → color v ≠ color w)

/-- **Albertson–Grossman–Haas partial list coloring conjecture.** Let $G$ be a finite simple graph
on $n$ vertices whose choice number $q$ is positive, let $t \le q$ be a natural number, and assign
to each vertex $v$ a list $L(v)$ of exactly $t$ colors. Then there is a set $S$ of vertices of $G$
that is partially list-colorable from $L$ (the subgraph of $G$ induced by $S$ has a proper
coloring giving each vertex a color from its list) and satisfies $tn \le q|S|$, that is,
$|S| \ge tn/q$. -/
def conjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ),
    0 < q → G.IsChoiceNumber q →
    ∀ (t : ℕ), t ≤ q →
    ∀ (C : Type) [DecidableEq C] (lists : V → Finset C),
    (∀ v, (lists v).card = t) →
    ∃ S : Finset V, IsPartialListColoring G lists S ∧ t * Fintype.card V ≤ q * S.card

open MathlibExt.GraphTheory.PartialListColoringWanted.Noel

/--
**Negation of the Albertson–Grossman–Haas partial list coloring conjecture, as a statement.** The
statement that there exist a finite simple graph $G$ on $n$ vertices whose choice number $q$ is
positive, a natural number $t \le q$, and an assignment to each vertex $v$ of a list $L(v)$ of
exactly $t$ colors, such that every set $S$ of vertices of $G$ whose induced subgraph has a proper
coloring giving each vertex a color from its list satisfies $q|S| < tn$.

Kaul, Mudrock and Pelsmajer (2021, §1.1) write: "While the Partial List Coloring Conjecture is still
open, some weaker general lower bounds are known". The unrefereed preprint J. A. Noel, "The Partial
List Colouring Conjecture is False", arXiv:2609.23291v1 (20 September 2026), states in its abstract:
"We exhibit a graph $G$ with $14$ vertices and list chromatic number equal to $3$ such that there is
a $2$-list assignment $L$ of $G$ such that at most $9$ vertices of $G$ can be properly coloured from
$L$. This disproves the Partial List Colouring Conjecture of Albertson, Grossman and Haas."

As of 7 December 2026, the Lean statement
`MathlibExt.Combinatorics.PartialListColoringProportionalBoundWanted.conjecture_refuted` is proved
in this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

Source: M. O. Albertson, S. Grossman and R. Haas, Partial list colorings, Discrete Math. 214(1–3)
(2000), 235–240, https://doi.org/10.1016/S0012-365X(99)00315-5; H. Kaul, J. A. Mudrock and M. J.
Pelsmajer, Partial DP-coloring of graphs, Discrete Math. 344(4) (2021), 112306, §1.1,
https://doi.org/10.1016/j.disc.2021.112306 (quoted from arXiv:2003.02687v2, p. 2); J. A. Noel, The
Partial List Colouring Conjecture is False, arXiv:2609.23291v1 (2026), abstract,
https://arxiv.org/abs/2609.23291v1.
-/
theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨S, ⟨color, hmem, hproper⟩, hsize⟩ :=
    h V G 3 (by decide) isChoiceNumber_three 2 (by decide) ℕ L card_L
  -- The nine-vertex bound uses a total function whose values are tested only on S.
  let c (v : V) := if hv : v ∈ S then color ⟨v, hv⟩ else 0
  have h9 : S.card ≤ 9 := by
    apply card_le_nine (c := c)
    constructor
    · intro v hv
      simpa [c, hv] using hmem ⟨v, hv⟩
    · intro v hv w hw hadj
      simpa [c, hv, hw] using hproper ⟨v, hv⟩ ⟨w, hw⟩ hadj
  have h14 : Fintype.card V = 14 := by decide
  omega

end MathlibExt.Combinatorics.PartialListColoringProportionalBoundWanted
