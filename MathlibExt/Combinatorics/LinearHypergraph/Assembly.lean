/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Cases
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements
import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Constants
import MathlibExt.Combinatorics.LinearHypergraph.LargeMedium
import MathlibExt.Combinatorics.LinearHypergraph.MolloyReedBridge
import MathlibExt.Combinatorics.LinearHypergraph.KahnListColoring
import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
import MathlibExt.Combinatorics.LinearHypergraph.Absorption
import MathlibExt.Combinatorics.LinearHypergraph.NibbleColouring
import MathlibExt.Combinatorics.SimpleGraph.QuasirandomClassOne
import MathlibExt.Combinatorics.SimpleGraph.QuasirandomOneFactorization

/-!
# The Erdős–Faber–Lovász theorem for large $n$

The proof of Theorem 1.1 in Section 11 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and
D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618
(arXiv:2101.04698): for all sufficiently large $n$, every linear hypergraph on $n$ vertices
all of whose edges have at least two vertices is $n$-edge-colourable.

The constants are fixed by `exists_consts` (the hierarchy (2.1)); for each large $n$, Theorem 6.1
gives a Type A or Type B colouring of the medium and large edges (Step 1), and the three cases
$A_1$, $A_2$, $B$ of Definition 11.1 are `edgeColorable_typeA1`, `edgeColorable_typeA2` and
`edgeColorable_typeB`.

## Main results

* `edgeColorable_of_inst`: Theorem 1.1 at a fixed large $n$.
* `efl_no_singleton_of_statements`, `efl_of_statements`: Theorem 1.1, finite forms, from
  Theorem 4.5.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset

/-- **Theorem 1.1 at a fixed $n$** (Kang–Kelly–Kühn–Methuku–Osthus, Theorem 1.1, the proof of
Section 11). Let the constants of the hierarchy (2.1) satisfy **Arithmetic conditions on the
constants**, and let $n$ be a natural number at which **The results used, at $n$** holds for
these constants. Then every linear hypergraph $H$ on a finite vertex set $V$ with $|V| = n$, all
of whose edges have at least two vertices, admits a proper edge colouring with colours in
$[n] = \{0, \dots, n - 1\}$: distinct edges that share a vertex get distinct colours.

The proof applies Theorem 6.1 to the edges with more than $r_1$ vertices (Step 1) and then
follows Type $A_1$, $A_2$ or $B$ of Definition 11.1.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 11, proof of Theorem 1.1)][kang2023efl]. -/
theorem edgeColorable_of_inst (K : Consts) (hK : K.Good) {n : ℕ} (hI : K.Inst n)
    (V : Type) [Fintype V] [DecidableEq V] (hV : Fintype.card V = n) (H : Finset (Finset V))
    (hH : IsLinear H) (h2 : ∀ e ∈ H, 2 ≤ e.card) : EdgeColorable H n := by
  subst hV
  rcases hI.1 V rfl (largerEdges H K.r₁) (hH.mono largerEdges_subset)
      (fun e he => (Finset.mem_filter.1 he).2) with ⟨φ, hA⟩ | ⟨φ, hB⟩
  · by_cases hfull : IsFull H K.ρ₁ K.ε₁
    · exact edgeColorable_typeA2 K hK hI H hH h2 φ hA hfull
    · exact edgeColorable_typeA1 K hK hI H hH h2 φ hA hfull
  · exact edgeColorable_typeB K hK hI H hH h2 φ hB

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Theorem 1.1**, for hypergraphs whose edges have at least
two vertices, assuming Theorem 4.5. Suppose that Vizing's theorem holds in the form of
Theorem 4.5: every graph $G$ in which every vertex lies in at most $D$ edges admits a proper edge
colouring with $D + 1$ colours, and one with $D$ colours if moreover $D > 0$ and at most two
vertices lie in exactly $D$ edges. Then for every sufficiently large $n$, every linear
hypergraph on a finite vertex set with $n$ elements, all of whose edges have at least two
vertices, admits a proper edge colouring with colours in $[n] = \{0, \dots, n - 1\}$.

The paper states Theorem 1.1 for all linear hypergraphs and assumes at the start of Section 11,
without loss of generality, that there are no singleton edges; this statement covers that case.
Theorem 6.1, Lemma 8.2, Lemma 8.3 and Theorem 9.5 enter as theorems of this library.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Theorem 1.1 and Section 11)][kang2023efl]. -/
theorem efl_no_singleton_of_statements (h45 : Thm45Statement) : EFLNoSingletonStatement := by
  have h46 : Thm46wStatement := thm_4_6w PseudorandomMatching.cor_4_3
  obtain ⟨K, hK, hI⟩ := exists_consts h45 (thm_6_1 thm_6_4 h46)
    (lemma_8_2 PseudorandomMatching.cor_4_3 lemma_7_6 lemma_7_7) (lemma_8_3 h46 lemma_7_11)
    (thm_9_5 shan_thm_3_3)
  filter_upwards [hI] with n hn V _ _ hV H hH h2
  exact edgeColorable_of_inst K hK hn V hV H hH h2

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Theorem 1.1**, on the vertex set
$\{0, \dots, n - 1\}$, for hypergraphs whose edges have at least two vertices, assuming
Theorem 4.5. Suppose that Vizing's theorem holds in the form of Theorem 4.5: every graph $G$ in
which every vertex lies in at most $D$ edges admits a proper edge colouring with $D + 1$ colours,
and one with $D$ colours if moreover $D > 0$ and at most two vertices lie in exactly $D$ edges.
Then for every sufficiently large $n$, every linear hypergraph $H$ on
$\{0, \dots, n - 1\}$ all of whose edges have at least two vertices admits a proper edge colouring
with colours in $\{0, \dots, n - 1\}$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Theorem 1.1)][kang2023efl]. -/
theorem efl_of_statements (h45 : Thm45Statement) : EFLFiniteStatement :=
  eflFinite_of_noSingleton (efl_no_singleton_of_statements h45)

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
