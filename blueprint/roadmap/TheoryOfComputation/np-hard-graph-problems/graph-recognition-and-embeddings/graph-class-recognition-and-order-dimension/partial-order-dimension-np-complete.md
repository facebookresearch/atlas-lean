# PARTIAL ORDER DIMENSION is NP-complete

The decision problem PARTIAL ORDER DIMENSION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTIAL ORDER DIMENSION belongs to NP](part-02/partial-order-dimension-mem-np.md), and [SAT reduces to PARTIAL ORDER DIMENSION](part-02/sat-dec-poly-many-one-red-partial-order-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Partial Order Dimension Dec](partial-order-dimension-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTIAL ORDER DIMENSION belongs to NP](part-02/partial-order-dimension-mem-np.md)
- [SAT reduces to PARTIAL ORDER DIMENSION](part-02/sat-dec-poly-many-one-red-partial-order-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), open problem [OPEN7] PARTIAL ORDER DIMENSION.
- S. Felsner, I. Mustaţă and M. Pergel, "The complexity of the partial order dimension problem: closing the gap", SIAM Journal on Discrete Mathematics 31 (2017), 172-189, doi:10.1137/15M1007720, Section 1 (whether a partial order has dimension at most $k$ is NP-complete for every fixed $k \ge 3$).
- M. Yannakakis, "The complexity of the partial order dimension problem", SIAM Journal on Algebraic and Discrete Methods 3(3) (1982), 351-358, doi:10.1137/0603036.
