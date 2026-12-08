# STRIP PACKING is NP-complete

The STRIP PACKING decision problem belongs to NP, and every
decision problem $L$ in NP reduces to STRIP PACKING by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STRIP PACKING belongs to NP](strip-packing-mem-np.md), and [SAT reduces to STRIP PACKING](sat-dec-poly-many-one-red-strip-packing.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The STRIP PACKING decision problem](strip-packing-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STRIP PACKING belongs to NP](strip-packing-mem-np.md)
- [SAT reduces to STRIP PACKING](sat-dec-poly-many-one-red-strip-packing.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), STRIP PACKING (axis-aligned, no rotations).
