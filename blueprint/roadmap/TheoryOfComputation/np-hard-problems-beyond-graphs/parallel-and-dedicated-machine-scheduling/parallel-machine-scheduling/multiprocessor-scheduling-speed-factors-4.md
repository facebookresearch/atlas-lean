# MULTIPROCESSOR SCHEDULING WITH SPEED FACTORS is NP-complete

The decision problem MULTIPROCESSOR SCHEDULING WITH SPEED FACTORS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPROCESSOR SCHEDULING WITH SPEED FACTORS belongs to NP](part-01/multiprocessor-scheduling-speed-factors-4-2.md), and [SAT reduces to MULTIPROCESSOR SCHEDULING WITH SPEED FACTORS](part-01/sat-dec-poly-many-one-red-multiprocessor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTIPROCESSOR SCHEDULING WITH SPEED FACTORS as a decision problem](multiprocessor-scheduling-speed-factors-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPROCESSOR SCHEDULING WITH SPEED FACTORS belongs to NP](part-01/multiprocessor-scheduling-speed-factors-4-2.md)
- [SAT reduces to MULTIPROCESSOR SCHEDULING WITH SPEED FACTORS](part-01/sat-dec-poly-many-one-red-multiprocessor.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem MINIMUM MULTIPROCESSOR SCHEDULING WITH SPEED FACTORS.
- M. R. Garey and D. S. Johnson, ""Strong" NP-completeness results: motivation, examples, and implications", Journal of the ACM 25 (1978), 499-508, doi:10.1145/322077.322090 (MULTIPROCESSOR SCHEDULING is NP-complete in the strong sense).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS8] MULTIPROCESSOR SCHEDULING.
