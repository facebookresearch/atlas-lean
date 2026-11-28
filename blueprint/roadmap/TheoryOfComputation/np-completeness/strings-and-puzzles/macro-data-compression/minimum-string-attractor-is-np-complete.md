# MINIMUM STRING ATTRACTOR is NP-complete

The decision problem [MINIMUM STRING ATTRACTOR](minimum-string-attractor-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM STRING ATTRACTOR belongs to NP](minimum-string-attractor-mem-np.md), and [SAT reduces to MINIMUM STRING ATTRACTOR](sat-dec-poly-many-one-red-minimum-string.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum String Attractor Dec](minimum-string-attractor-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM STRING ATTRACTOR belongs to NP](minimum-string-attractor-mem-np.md)
- [SAT reduces to MINIMUM STRING ATTRACTOR](sat-dec-poly-many-one-red-minimum-string.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Kempa and Prezza (2018), Theorem 4.2 with `k = n`.
