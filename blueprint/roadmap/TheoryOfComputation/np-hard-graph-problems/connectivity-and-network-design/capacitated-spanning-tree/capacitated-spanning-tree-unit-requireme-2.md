# CAPACITATED SPANNING TREE with all requirements 1 and all capacities 3 is NP-complete

The CAPACITATED SPANNING TREE with unit requirements and capacities 3 decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CAPACITATED SPANNING TREE with all requirements 1 and all capacities 3 belongs to NP](capacitated-spanning-tree-unit-requireme-2-2.md), and [SAT reduces to CAPACITATED SPANNING TREE with all requirements 1 and all capacities 3](sat-dec-poly-many-one-red-capacitated-sp-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CAPACITATED SPANNING TREE with unit requirements and capacities 3 as a decision problem](capacitated-spanning-tree-unit-requireme.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CAPACITATED SPANNING TREE with all requirements 1 and all capacities 3 belongs to NP](capacitated-spanning-tree-unit-requireme-2-2.md)
- [SAT reduces to CAPACITATED SPANNING TREE with all requirements 1 and all capacities 3](sat-dec-poly-many-one-red-capacitated-sp-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND5] CAPACITATED SPANNING TREE, p. 207 (comment: "NP-complete in the strong sense, even if all requirements are 1 and all capacities are equal to 3").
- C. H. Papadimitriou, "The complexity of the capacitated tree problem", Networks 8 (1978), 217-230, doi:10.1002/net.3230080306.
