# ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3 is NP-complete

The decision problem [ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3](ensemble-computation-non-disjoint-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3 belongs to NP](ensemble-computation-non-disjoint-mem-np.md), and [SAT reduces to ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3](sat-dec-poly-many-one-red-ensemble-compu.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Ensemble Computation Non Disjoint Dec](ensemble-computation-non-disjoint-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3 belongs to NP](ensemble-computation-non-disjoint-mem-np.md)
- [SAT reduces to ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3](sat-dec-poly-many-one-red-ensemble-compu.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [PO9] ENSEMBLE COMPUTATION, comment ("Remains NP-complete even if each `c ∈ C` satisfies `|c| ≤ 3`. The analogous problem in which `xᵢ` and `yᵢ` need not be disjoint for `1 ≤ i ≤ j` is also NP-complete under the same restriction"); the entry's reference is "[Garey and Johnson, ——]. Transformation from VERTEX COVER (see Section 3.2.2)", the book's Theorem 3.6.
