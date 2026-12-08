# DIRECTED RURAL POSTMAN is NP-complete

The DIRECTED RURAL POSTMAN decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DIRECTED RURAL POSTMAN belongs to NP](directed-rural-postman-mem-np.md), and [SAT reduces to DIRECTED RURAL POSTMAN](sat-dec-poly-many-one-red-directed-rural.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DIRECTED RURAL POSTMAN as a decision problem](directed-rural-postman-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DIRECTED RURAL POSTMAN belongs to NP](directed-rural-postman-mem-np.md)
- [SAT reduces to DIRECTED RURAL POSTMAN](sat-dec-poly-many-one-red-directed-rural.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND27] RURAL POSTMAN, comment on p. 213 ("as does the corresponding problem for directed graphs").
- J. K. Lenstra and A. H. G. Rinnooy Kan, "On general routing problems", Networks 6 (1976), 273-280, doi:10.1002/net.3230060305, Theorem (p. 275: the rural postman problem is NP-complete "both in the case that G is undirected and in the case that G is directed").
