# UNDIRECTED FLOW WITH LOWER BOUNDS is NP-complete

The decision problem [UNDIRECTED FLOW WITH LOWER BOUNDS](undirected-flow-with-lower-bounds-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNDIRECTED FLOW WITH LOWER BOUNDS belongs to NP](undirected-flow-with-lower-bounds-mem-np.md), and [SAT reduces to UNDIRECTED FLOW WITH LOWER BOUNDS](sat-dec-poly-many-one-red-undirected-flo-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Undirected Flow With Lower Bounds Dec](undirected-flow-with-lower-bounds-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNDIRECTED FLOW WITH LOWER BOUNDS belongs to NP](undirected-flow-with-lower-bounds-mem-np.md)
- [SAT reduces to UNDIRECTED FLOW WITH LOWER BOUNDS](sat-dec-poly-many-one-red-undirected-flo-2.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND37] UNDIRECTED FLOW WITH LOWER BOUNDS.
- A. Itai, "Two-commodity flow", Journal of the ACM 25 (1978), 596-611, doi:10.1145/322092.322100.
