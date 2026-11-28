# NNI DISTANCE is NP-complete

The decision problem [NNI DISTANCE](nni-distance-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NNI DISTANCE belongs to NP](nni-distance-mem-np.md), and [SAT reduces to NNI DISTANCE](sat-dec-poly-many-one-red-nni-distance.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Nni Distance Dec](nni-distance-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NNI DISTANCE belongs to NP](nni-distance-mem-np.md)
- [SAT reduces to NNI DISTANCE](sat-dec-poly-many-one-red-nni-distance.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- DasGupta, He, Jiang, Li, Tromp and Zhang (2000), Theorem 1.
