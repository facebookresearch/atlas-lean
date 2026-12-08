# CYCLE RANK is NP-complete

The CYCLE RANK decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CYCLE RANK belongs to NP](cycle-rank-mem-np.md), and [SAT reduces to CYCLE RANK](sat-dec-poly-many-one-red-cycle-rank.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CYCLE RANK as a decision problem](cycle-rank-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CYCLE RANK belongs to NP](cycle-rank-mem-np.md)
- [SAT reduces to CYCLE RANK](sat-dec-poly-many-one-red-cycle-rank.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. Gruber, "Digraph complexity measures and applications in formal language theory", Discrete Mathematics and Theoretical Computer Science 14(2) (2012), 189-204, doi:10.46298/dmtcs.583, Definition 1 and Theorem 10.
- L. C. Eggan, "Transition graphs and the star-height of regular events", Michigan Mathematical Journal 10(4) (1963), 385-397, doi:10.1307/mmj/1028998975 (definition of cycle rank).
