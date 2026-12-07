# CONJUNCTIVE QUERY FOLDABILITY is NP-complete

The decision problem [CONJUNCTIVE QUERY FOLDABILITY](conjunctive-query-foldability-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONJUNCTIVE QUERY FOLDABILITY belongs to NP](conjunctive-query-foldability-mem-np.md), and [SAT reduces to CONJUNCTIVE QUERY FOLDABILITY](sat-dec-poly-many-one-red-conjunctive-qu.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Conjunctive Query Foldability Dec](conjunctive-query-foldability-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONJUNCTIVE QUERY FOLDABILITY belongs to NP](conjunctive-query-foldability-mem-np.md)
- [SAT reduces to CONJUNCTIVE QUERY FOLDABILITY](sat-dec-poly-many-one-red-conjunctive-qu.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR30] CONJUNCTIVE QUERY FOLDABILITY, p. 233 (reference [Chandra and Merlin, 1977]; transformation from GRAPH 3-COLORABILITY).
- A. K. Chandra and P. M. Merlin, "Optimal implementation of conjunctive queries in relational data bases", Proceedings of the 9th Annual ACM Symposium on Theory of Computing (STOC 1977), 77-90, doi:10.1145/800105.803397.
