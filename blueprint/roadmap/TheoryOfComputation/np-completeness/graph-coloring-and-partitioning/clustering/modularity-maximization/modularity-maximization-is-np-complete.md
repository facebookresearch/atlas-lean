# MODULARITY MAXIMIZATION is NP-complete

The decision problem [MODULARITY MAXIMIZATION](modularity-maximization-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MODULARITY MAXIMIZATION belongs to NP](modularity-maximization-mem-np.md), and [SAT reduces to MODULARITY MAXIMIZATION](sat-dec-poly-many-one-red-modularity-max.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Modularity Maximization Dec](modularity-maximization-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MODULARITY MAXIMIZATION belongs to NP](modularity-maximization-mem-np.md)
- [SAT reduces to MODULARITY MAXIMIZATION](sat-dec-poly-many-one-red-modularity-max.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Brandes, Delling, Gaertler, Görke, Hoefer, Nikoloski and Wagner (2008), Theorem 3.
