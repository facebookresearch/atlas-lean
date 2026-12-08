# MODULARITY MAXIMIZATION is NP-complete

The decision problem [MODULARITY MAXIMIZATION](modularity-maximization-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MODULARITY MAXIMIZATION belongs to NP](modularity-maximization-mem-np.md), and [SAT reduces to MODULARITY MAXIMIZATION](sat-dec-poly-many-one-red-modularity-max.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Modularity Maximization Dec](modularity-maximization-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MODULARITY MAXIMIZATION belongs to NP](modularity-maximization-mem-np.md)
- [SAT reduces to MODULARITY MAXIMIZATION](sat-dec-poly-many-one-red-modularity-max.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- U. Brandes, D. Delling, M. Gaertler, R. Görke, M. Hoefer, Z. Nikoloski and D. Wagner, "On modularity clustering", IEEE Transactions on Knowledge and Data Engineering 20(2) (2008), 172-188, doi:10.1109/TKDE.2007.190689 (arXiv:physics/0608255: Problem 1 (Modularity) and Theorem 3, "Modularity is strongly NP-complete", by a transformation from 3-PARTITION).
