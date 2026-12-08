# LINEAR COMPLEMENTARITY is NP-complete

The decision problem [LINEAR COMPLEMENTARITY](linear-complementarity-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LINEAR COMPLEMENTARITY belongs to NP](linear-complementarity-mem-np.md), and [SAT reduces to LINEAR COMPLEMENTARITY](sat-dec-poly-many-one-red-linear-complem.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Linear Complementarity Dec](linear-complementarity-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [LINEAR COMPLEMENTARITY belongs to NP](linear-complementarity-mem-np.md)
- [SAT reduces to LINEAR COMPLEMENTARITY](sat-dec-poly-many-one-red-linear-complem.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. J. Chung, "NP-completeness of the linear complementarity problem", Journal of Optimization Theory and Applications 60 (1989), 393-399, doi:10.1007/BF00940344.
