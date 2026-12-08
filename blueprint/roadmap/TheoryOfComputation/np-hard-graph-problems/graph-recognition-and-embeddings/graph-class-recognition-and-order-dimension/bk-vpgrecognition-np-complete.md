# B_k-VPG RECOGNITION is NP-complete

For every natural number $k$, the decision problem B_k-VPG RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECOGNITION OF B_k-VPG graphs belongs to NP for every fixed `k`](part-01/bk-vpgrecognition-mem-np.md), and [SAT reduces to RECOGNITION OF B_k-VPG graphs for every fixed `k`](part-01/sat-dec-poly-many-one-red-bk-vpgrecognit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Bk VPGRecognition Dec](bk-vpgrecognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECOGNITION OF B_k-VPG graphs belongs to NP for every fixed `k`](part-01/bk-vpgrecognition-mem-np.md)
- [SAT reduces to RECOGNITION OF B_k-VPG graphs for every fixed `k`](part-01/sat-dec-poly-many-one-red-bk-vpgrecognit.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Chaplick, V. Jelínek, J. Kratochvíl and T. Vyskočil, "Bend-bounded path intersection graphs: sausages, noodles, and waffles on a grill", WG 2012, Lecture Notes in Computer Science 7551 (2012), 274-285, doi:10.1007/978-3-642-34611-8_28.
