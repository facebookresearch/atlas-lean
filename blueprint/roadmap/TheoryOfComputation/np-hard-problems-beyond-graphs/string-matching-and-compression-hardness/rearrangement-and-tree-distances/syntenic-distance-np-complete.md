# SYNTENIC DISTANCE is NP-complete

The decision problem SYNTENIC DISTANCE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SYNTENIC DISTANCE belongs to NP](syntenic-distance-mem-np.md), and [SAT reduces to SYNTENIC DISTANCE](sat-dec-poly-many-one-red-syntenic-dista.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Syntenic Distance Dec](syntenic-distance-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SYNTENIC DISTANCE belongs to NP](syntenic-distance-mem-np.md)
- [SAT reduces to SYNTENIC DISTANCE](sat-dec-poly-many-one-red-syntenic-dista.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- B. DasGupta, T. Jiang, S. Kannan, M. Li and E. Sweedyk, "On the complexity and approximation of syntenic distance", Discrete Applied Mathematics 88 (1998), 59-82, doi:10.1016/S0166-218X(98)00066-3; Definition 2.1 and Theorem 3.1 are numbered as in the conference version (RECOMB 1997).
