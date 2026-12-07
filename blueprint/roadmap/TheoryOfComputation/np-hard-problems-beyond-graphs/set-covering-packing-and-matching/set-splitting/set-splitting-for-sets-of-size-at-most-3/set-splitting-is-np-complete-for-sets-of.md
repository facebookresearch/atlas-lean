# SET SPLITTING is NP-complete for sets of size at most 3

The decision problem [SET SPLITTING](set-splitting-set-size-at-most-three-dec.md), restricted to collections whose sets all have at most 3 elements, belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SET SPLITTING belongs to NP for sets of size at most 3](set-splitting-set-size-at-most-three-mem.md), and [SAT reduces to SET SPLITTING for sets of size at most 3](sat-dec-poly-many-one-red-set-splitting-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Set Splitting Set Size At Most Three Dec](set-splitting-set-size-at-most-three-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SET SPLITTING belongs to NP for sets of size at most 3](set-splitting-set-size-at-most-three-mem.md)
- [SAT reduces to SET SPLITTING for sets of size at most 3](sat-dec-poly-many-one-red-set-splitting-2.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 221, problem [SP4] SET SPLITTING (comment: remains NP-complete even if all `c ∈ C` have `|c| ≤ 3`).
- L. Lovász, "Coverings and colorings of hypergraphs", in *Proceedings of the Fourth Southeastern Conference on Combinatorics, Graph Theory, and Computing*, Utilitas Mathematica (1973), 3-12.
