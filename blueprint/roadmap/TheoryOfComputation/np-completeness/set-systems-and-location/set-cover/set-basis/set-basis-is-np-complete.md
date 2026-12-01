# SET BASIS is NP-complete

The decision problem [SET BASIS](set-basis-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SET BASIS belongs to NP](set-basis-mem-np.md), and [SAT reduces to SET BASIS](sat-dec-poly-many-one-red-set-basis.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Set Basis Dec](set-basis-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SET BASIS belongs to NP](set-basis-mem-np.md)
- [SAT reduces to SET BASIS](sat-dec-poly-many-one-red-set-basis.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SP7]; Stockmeyer (1975).
