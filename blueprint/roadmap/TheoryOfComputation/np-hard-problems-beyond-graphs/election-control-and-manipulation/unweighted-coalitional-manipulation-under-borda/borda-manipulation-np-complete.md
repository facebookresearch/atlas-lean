# UNWEIGHTED COALITIONAL MANIPULATION under Borda with two manipulators is NP-complete

The UNWEIGHTED COALITIONAL MANIPULATION under Borda with two manipulators decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNWEIGHTED COALITIONAL MANIPULATION under Borda with two manipulators belongs to NP](borda-manipulation-mem-np.md), and [SAT reduces to UNWEIGHTED COALITIONAL MANIPULATION under Borda with two manipulators](sat-dec-poly-many-one-red-borda-manipula.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNWEIGHTED COALITIONAL MANIPULATION under Borda with two manipulators as a decision problem](borda-manipulation-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNWEIGHTED COALITIONAL MANIPULATION under Borda with two manipulators belongs to NP](borda-manipulation-mem-np.md)
- [SAT reduces to UNWEIGHTED COALITIONAL MANIPULATION under Borda with two manipulators](sat-dec-poly-many-one-red-borda-manipula.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. Betzler, R. Niedermeier and G. J. Woeginger, "Unweighted coalitional manipulation under the Borda rule is NP-hard", Proceedings of the 22nd International Joint Conference on Artificial Intelligence (IJCAI 2011), 55-60, doi:10.5591/978-1-57735-516-8/IJCAI11-021 (Section 2, definition of BORDA MANIPULATION; Theorem 3.1).
- J. Davies, G. Katsirelos, N. Narodytska and T. Walsh, "Complexity of and algorithms for Borda manipulation", Proceedings of the 25th AAAI Conference on Artificial Intelligence (AAAI 2011), 657-662, doi:10.1609/aaai.v25i1.7873.
