# NNI DISTANCE is NP-complete

The decision problem NNI DISTANCE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NNI DISTANCE belongs to NP](nni-distance-mem-np.md), and [SAT reduces to NNI DISTANCE](sat-dec-poly-many-one-red-nni-distance.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Nni Distance Dec](nni-distance-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NNI DISTANCE belongs to NP](nni-distance-mem-np.md)
- [SAT reduces to NNI DISTANCE](sat-dec-poly-many-one-red-nni-distance.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- B. DasGupta, X. He, T. Jiang, M. Li, J. Tromp and L. Zhang, "On computing the nearest neighbor interchange distance", in *Discrete Mathematical Problems with Medical Applications*, DIMACS Series in Discrete Mathematics and Theoretical Computer Science 55 (2000), 125-143, doi:10.1090/dimacs/055/09 (Section 1: nni operations and the nni distance; Theorem 1: "Let `T1` and `T2` be two trees with unique leaf labels and `k` be an integer. It is NP-complete to decide if `Dnni(T1, T2) ≤ k`"; conference version in the Proceedings of the Eighth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 1997), 427-436).
