# CAPACITATED SPANNING TREE with capacities 2 and 0-1 requirements and lengths is NP-complete

The CAPACITATED SPANNING TREE with capacities 2 and 0-1 requirements and lengths decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CAPACITATED SPANNING TREE with capacities 2 and 0-1 requirements and lengths belongs to NP](capacitated-spanning-tree-capacity-two-m.md), and [SAT reduces to CAPACITATED SPANNING TREE with capacities 2 and 0-1 requirements and lengths](sat-dec-poly-many-one-red-capacitated-sp.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CAPACITATED SPANNING TREE with capacities 2 and 0-1 requirements and lengths as a decision problem](capacitated-spanning-tree-capacity-two-d.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CAPACITATED SPANNING TREE with capacities 2 and 0-1 requirements and lengths belongs to NP](capacitated-spanning-tree-capacity-two-m.md)
- [SAT reduces to CAPACITATED SPANNING TREE with capacities 2 and 0-1 requirements and lengths](sat-dec-poly-many-one-red-capacitated-sp.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND5] CAPACITATED SPANNING TREE, comment (p. 207): "remains NP-complete if all capacities are 2, all requirements 0 or 1, and all edge lengths 0 or 1 [Even and Johnson, 1977]" (S. Even and D. S. Johnson, unpublished results, 1977, as listed in Garey and Johnson's references).
