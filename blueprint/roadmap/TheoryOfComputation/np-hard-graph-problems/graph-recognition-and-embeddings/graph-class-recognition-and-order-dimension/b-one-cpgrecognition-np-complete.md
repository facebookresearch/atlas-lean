# B1-CPG RECOGNITION is NP-complete

The decision problem B1-CPG RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`B₁`-CPG GRAPH RECOGNITION belongs to NP](part-01/b-one-cpgrecognition-mem-np.md), and [SAT reduces to `B₁`-CPG GRAPH RECOGNITION](part-01/sat-dec-poly-many-one-red-b-one-cpgrecog.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [B One CPGRecognition Dec](b-one-cpgrecognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`B₁`-CPG GRAPH RECOGNITION belongs to NP](part-01/b-one-cpgrecognition-mem-np.md)
- [SAT reduces to `B₁`-CPG GRAPH RECOGNITION](part-01/sat-dec-poly-many-one-red-b-one-cpgrecog.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. Champseix, E. Galby, A. Munaro and B. Ries, "CPG graphs: Some structural and hardness results", Discrete Applied Mathematics 290 (2021), 17-35, doi:10.1016/j.dam.2020.11.018 (arXiv:1903.01805; Section 1: the definition of CPG and `B_k`-CPG graphs; Theorem 9: "Recognition is NP-complete in `B_k`-CPG for any `k ≥ 1`").
- ISGCI (https://www.graphclasses.org/classes/gc_1338.html), class B_1-CPG, problem "Recognition": NP-complete, citing Champseix, Galby, Munaro and Ries.
