# B0-CPG GRAPH RECOGNITION is NP-complete

The decision problem B0-CPG GRAPH RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [B0-CPG GRAPH RECOGNITION belongs to NP](part-01/b-zero-cpgrecognition-mem-np.md), and [SAT reduces to B0-CPG GRAPH RECOGNITION](part-01/sat-dec-poly-many-one-red-b-zero-cpgreco.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [B Zero CPGRecognition Dec](b-zero-cpgrecognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [B0-CPG GRAPH RECOGNITION belongs to NP](part-01/b-zero-cpgrecognition-mem-np.md)
- [SAT reduces to B0-CPG GRAPH RECOGNITION](part-01/sat-dec-poly-many-one-red-b-zero-cpgreco.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Z. Deniz, E. Galby, A. Munaro and B. Ries, "On contact graphs of paths on a grid", Graph Drawing and Network Visualization (GD 2018), Lecture Notes in Computer Science 11282 (2018), 317-330, doi:10.1007/978-3-030-04414-5_22, Theorem 2 (arXiv:1803.03468).
