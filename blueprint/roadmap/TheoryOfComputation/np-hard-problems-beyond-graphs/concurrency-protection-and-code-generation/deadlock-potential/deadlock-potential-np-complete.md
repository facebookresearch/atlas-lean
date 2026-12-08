# DEADLOCK POTENTIAL is NP-complete

The DEADLOCK POTENTIAL decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DEADLOCK POTENTIAL belongs to NP](deadlock-potential-mem-np.md), and [SAT reduces to DEADLOCK POTENTIAL](sat-dec-poly-many-one-red-deadlock-poten.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DEADLOCK POTENTIAL as a decision problem](deadlock-potential-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DEADLOCK POTENTIAL belongs to NP](deadlock-potential-mem-np.md)
- [SAT reduces to DEADLOCK POTENTIAL](sat-dec-poly-many-one-red-deadlock-poten.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 4(3) (1983), 286-300, doi:10.1016/0196-6774(83)90028-7, problem DEADLOCK POTENTIAL.
- T. Minoura, "Deadlock avoidance revisited", Journal of the ACM 29(4) (1982), 1023-1048, doi:10.1145/322344.322351.
