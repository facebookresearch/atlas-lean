# ONE-SIDED CROSSING MINIMIZATION is NP-complete

The decision problem [ONE-SIDED CROSSING MINIMIZATION](one-sided-crossing-minimization-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ONE-SIDED CROSSING MINIMIZATION belongs to NP](one-sided-crossing-minimization-mem-np.md), and [SAT reduces to ONE-SIDED CROSSING MINIMIZATION](sat-dec-poly-many-one-red-one-sided-cros.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [One Sided Crossing Minimization Dec](one-sided-crossing-minimization-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ONE-SIDED CROSSING MINIMIZATION belongs to NP](one-sided-crossing-minimization-mem-np.md)
- [SAT reduces to ONE-SIDED CROSSING MINIMIZATION](sat-dec-poly-many-one-red-one-sided-cros.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Eades and Wormald (1994); Muñoz, Unger and Vrt'o (2002).
