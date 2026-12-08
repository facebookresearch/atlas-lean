# BUILDING PUZZLE is NP-complete

The decision problem BUILDING PUZZLE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BUILDING PUZZLE (SKYSCRAPERS) belongs to NP](building-puzzle-mem-np.md), and [SAT reduces to BUILDING PUZZLE (SKYSCRAPERS)](sat-dec-poly-many-one-red-building-puzzl.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Building Puzzle Dec](building-puzzle-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BUILDING PUZZLE (SKYSCRAPERS) belongs to NP](building-puzzle-mem-np.md)
- [SAT reduces to BUILDING PUZZLE (SKYSCRAPERS)](sat-dec-poly-many-one-red-building-puzzl.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. Iwamoto and Y. Matsui, "Computational complexity of building puzzles", IEICE Transactions on Fundamentals of Electronics, Communications and Computer Sciences E99-A(6) (2016), 1145-1148, doi:10.1587/transfun.E99.A.1145.
- problem statement as summarized in K. Haraguchi and R. Tanaka, "The building puzzle is still hard even in the single lined version", Journal of Information Processing 25 (2017), 730-734, doi:10.2197/ipsjjip.25.730.
