/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Logic.DadushTiwariSerialization

@[expose] public section

namespace WantedExt.Logic.DadushTiwariSerializationWanted

open MathlibExt.Logic.DadushTiwariSerializationWanted

/-- **Dadush–Tiwari serialization of enumerative branching proofs.** Let
$K \subseteq \mathbb R^n$ be compact and convex, and let $T$ be a finite rooted
enumerative branching proof with root relaxation $K$. At each nonempty node $v$,
its integer direction $a_v$ is nonzero and its rational bounds $l_v,u_v$ enclose
all values of $a_v\cdot x$ on $K_v$. At every node, including empty nodes, its
children are exactly the integers $b\in[l_v,u_v]$, with relaxation
$K_v\cap\{x:a_v\cdot x=b\}$. Every leaf is empty or has an integer-free interval;
an empty leaf also has an integer-free interval. Then there is a list $L$ of
integer directions whose successive Chvátal–Gomory cuts empty $K$, with
$\operatorname{length}(L)\le 2|T|-1$, where $|T|$ counts all nodes. Each cut
uses the rounded-down support supremum of the current relaxation. Empty initial
and intermediate relaxations are allowed, and the empty list applies no cuts.

Source: D. Dadush and S. Tiwari, *On the complexity of branching proofs*,
CCC 2020, LIPIcs 169, Article 34, doi:10.4230/LIPIcs.CCC.2020.34,
Theorem 4 (p. 34:10), Definition 12 (p. 34:13), and the Chvátal–Gomory
cut and cut-sequence definitions (pp. 34:4–34:5). -/
public theorem_wanted exists_cgSequence_eq_empty (n : ℕ) (K : Set (Fin n → ℝ))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (T : EnumerativeBranchingProof n K) :
    ∃ L : List (Fin n → ℤ), cgSequence K L = ∅ ∧ L.length ≤ 2 * T.nodes.card - 1

end WantedExt.Logic.DadushTiwariSerializationWanted
