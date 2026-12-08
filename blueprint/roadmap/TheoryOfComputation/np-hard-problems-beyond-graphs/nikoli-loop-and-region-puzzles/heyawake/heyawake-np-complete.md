# HEYAWAKE is NP-complete

The decision problem HEYAWAKE belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HEYAWAKE belongs to NP](heyawake-mem-np.md), and [SAT reduces to HEYAWAKE](sat-dec-poly-many-one-red-heyawake.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HEYAWAKE as a decision problem](heyawake-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HEYAWAKE belongs to NP](heyawake-mem-np.md)
- [SAT reduces to HEYAWAKE](sat-dec-poly-many-one-red-heyawake.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Holzer and O. Ruepp, "The troubles of interior design: a complexity analysis of the game Heyawake", Fun with Algorithms (FUN 2007), Lecture Notes in Computer Science 4475 (2007), 198-212, doi:10.1007/978-3-540-72914-3_18.
