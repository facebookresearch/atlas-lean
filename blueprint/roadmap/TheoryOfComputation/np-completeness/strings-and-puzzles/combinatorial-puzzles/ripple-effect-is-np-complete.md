# RIPPLE EFFECT is NP-complete

The decision problem [RIPPLE EFFECT](ripple-effect-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RIPPLE EFFECT belongs to NP](ripple-effect-mem-np.md), and [SAT reduces to RIPPLE EFFECT](sat-dec-poly-many-one-red-ripple-effect.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Ripple Effect Dec](ripple-effect-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RIPPLE EFFECT belongs to NP](ripple-effect-mem-np.md)
- [SAT reduces to RIPPLE EFFECT](sat-dec-poly-many-one-red-ripple-effect.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Takenaga, Aoyagi, Iwata and Kasai (2013).
