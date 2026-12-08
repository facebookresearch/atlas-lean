# ZERO FORCING NUMBER is NP-complete

The decision problem ZERO FORCING NUMBER belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ZERO FORCING NUMBER belongs to NP](zero-forcing-number-mem-np.md), and [SAT reduces to ZERO FORCING NUMBER](sat-dec-poly-many-one-red-zero-forcing-n.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ZERO FORCING NUMBER as a decision problem](zero-forcing-number-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ZERO FORCING NUMBER belongs to NP](zero-forcing-number-mem-np.md)
- [SAT reduces to ZERO FORCING NUMBER](sat-dec-poly-many-one-red-zero-forcing-n.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Fallat, K. Meagher and B. Yang, "On the complexity of the positive semidefinite zero forcing number", Linear Algebra and its Applications 491 (2016), 101-122, doi:10.1016/j.laa.2015.03.011, Corollary 3.4 (via B. Yang, "Fast-mixed searching and related problems on graphs", Theoretical Computer Science 507 (2013), 100-113, doi:10.1016/j.tcs.2013.04.015).
- A. Aazami, *Hardness results and approximation algorithms for some problems on graphs*, PhD thesis, University of Waterloo (2008), Theorem 2.3.1 (NP-hardness with node weights 0 and 1, on planar graphs).
