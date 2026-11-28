# `B₁`-CPG GRAPH RECOGNITION is NP-complete

The decision problem [`B₁`-CPG GRAPH RECOGNITION](b-one-cpgrecognition-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`B₁`-CPG GRAPH RECOGNITION belongs to NP](b-one-cpgrecognition-mem-np.md), and [SAT reduces to `B₁`-CPG GRAPH RECOGNITION](sat-dec-poly-many-one-red-b-one-cpgrecog.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [B One CPGRecognition Dec](b-one-cpgrecognition-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`B₁`-CPG GRAPH RECOGNITION belongs to NP](b-one-cpgrecognition-mem-np.md)
- [SAT reduces to `B₁`-CPG GRAPH RECOGNITION](sat-dec-poly-many-one-red-b-one-cpgrecog.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Champseix, Galby, Munaro and Ries (2021), Theorem 9; ISGCI, class `gc_1338`.
