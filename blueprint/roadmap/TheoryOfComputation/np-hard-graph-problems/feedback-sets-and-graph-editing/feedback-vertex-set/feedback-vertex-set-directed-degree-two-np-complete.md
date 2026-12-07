# FEEDBACK VERTEX SET is NP-complete on digraphs with in- and out-degree at most 2

The decision problem FEEDBACK VERTEX SET on digraphs with in- and out-degree at most 2 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK VERTEX SET belongs to NP on digraphs with in- and out-degree at most 2](feedback-vertex-set-directed-degree-two-2.md), and [SAT reduces to FEEDBACK VERTEX SET on digraphs with in- and out-degree at most 2](sat-dec-poly-many-one-red-feedback-verte.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK VERTEX SET on digraphs with in- and out-degree at most 2 as a decision problem](feedback-vertex-set-directed-degree-two-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK VERTEX SET belongs to NP on digraphs with in- and out-degree at most 2](feedback-vertex-set-directed-degree-two-2.md)
- [SAT reduces to FEEDBACK VERTEX SET on digraphs with in- and out-degree at most 2](sat-dec-poly-many-one-red-feedback-verte.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET, pp. 191-192 (comment: "Remains NP-complete for digraphs having no in- or out-degree exceeding 2, [...]", attributed to [Garey and Johnson, ——], unpublished).
- T. Bai, Y. Cao and M. Xiao, "Feedback set problems on bounded-degree (planar) graphs", Computing and Combinatorics (COCOON 2026), Lecture Notes in Computer Science, Springer (2026), 437-450, doi:10.1007/978-981-92-3309-0_33; numbering from the full version, arXiv:2605.11407 (2026), Corollary 3.
