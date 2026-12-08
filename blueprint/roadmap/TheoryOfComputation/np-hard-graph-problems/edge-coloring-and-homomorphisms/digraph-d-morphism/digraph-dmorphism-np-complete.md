# DIGRAPH D-MORPHISM is NP-complete

The DIGRAPH D-MORPHISM decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DIGRAPH D-MORPHISM belongs to NP](digraph-dmorphism-mem-np.md), and [SAT reduces to DIGRAPH D-MORPHISM](sat-dec-poly-many-one-red-digraph-dmorph.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DIGRAPH D-MORPHISM as a decision problem](digraph-dmorphism-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DIGRAPH D-MORPHISM belongs to NP](digraph-dmorphism-mem-np.md)
- [SAT reduces to DIGRAPH D-MORPHISM](sat-dec-poly-many-one-red-digraph-dmorph.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT53] DIGRAPH D-MORPHISM.
- A. S. Fraenkel and Y. Yesha, "Complexity of problems in games, graphs and algebraic equations", Discrete Applied Mathematics 1 (1979), 15-30, doi:10.1016/0166-218X(79)90012-X.
