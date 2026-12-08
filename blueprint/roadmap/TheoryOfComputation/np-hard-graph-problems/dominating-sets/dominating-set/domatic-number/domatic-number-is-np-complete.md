# DOMATIC NUMBER is NP-complete

The decision problem [DOMATIC NUMBER](domatic-number-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMATIC NUMBER belongs to NP](domatic-number-mem-np.md), and [3SAT reduces to DOMATIC NUMBER](sat3-dec-poly-many-one-red-domatic-numbe.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Domatic Number Dec](domatic-number-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMATIC NUMBER belongs to NP](domatic-number-mem-np.md)
- [3SAT reduces to DOMATIC NUMBER](sat3-dec-poly-many-one-red-domatic-numbe.md)
- [3SAT is NP-complete](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT3] DOMATIC NUMBER (transformation from 3SAT, credited there to unpublished work of Garey, Johnson, and Tarjan).
- H. Kaplan and R. Shamir, "The domatic number problem on some perfect graph families", Information Processing Letters 49 (1994), 51-56, doi:10.1016/0020-0190(94)90054-X (a published proof, already for split graphs and for bipartite graphs).
