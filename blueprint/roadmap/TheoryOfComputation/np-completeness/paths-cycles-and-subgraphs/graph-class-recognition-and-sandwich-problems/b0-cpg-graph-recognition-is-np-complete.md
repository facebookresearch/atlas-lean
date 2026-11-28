# B0-CPG GRAPH RECOGNITION is NP-complete

The decision problem [B0-CPG GRAPH RECOGNITION](b-zero-cpgrecognition-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [B0-CPG GRAPH RECOGNITION belongs to NP](b-zero-cpgrecognition-mem-np.md), and [SAT reduces to B0-CPG GRAPH RECOGNITION](sat-dec-poly-many-one-red-b-zero-cpgreco.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [B Zero CPGRecognition Dec](b-zero-cpgrecognition-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [B0-CPG GRAPH RECOGNITION belongs to NP](b-zero-cpgrecognition-mem-np.md)
- [SAT reduces to B0-CPG GRAPH RECOGNITION](sat-dec-poly-many-one-red-b-zero-cpgreco.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Deniz, Galby, Munaro and Ries (2018), Theorem 2.
