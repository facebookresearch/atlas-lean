# HORN CORE is NP-complete

The decision problem [HORN CORE](horn-core-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HORN CORE belongs to NP](horn-core-mem-np.md), and [SAT reduces to HORN CORE](sat-dec-poly-many-one-red-horn-core.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Horn Core Dec](horn-core-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HORN CORE belongs to NP](horn-core-mem-np.md)
- [SAT reduces to HORN CORE](sat-dec-poly-many-one-red-horn-core.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MAXIMUM HORN CORE; Kavvadias, Papadimitriou and Sideri (1993); Gogic, Papadimitriou and Sideri (1998), Theorem 1.
