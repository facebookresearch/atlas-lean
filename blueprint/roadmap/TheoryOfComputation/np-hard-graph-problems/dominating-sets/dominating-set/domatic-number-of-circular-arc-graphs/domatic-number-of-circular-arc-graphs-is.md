# DOMATIC NUMBER of circular-arc graphs is NP-complete

The decision problem [DOMATIC NUMBER of circular-arc graphs](domatic-number-circular-arc-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMATIC NUMBER of circular-arc graphs belongs to NP](domatic-number-circular-arc-mem-np.md), and [SAT reduces to DOMATIC NUMBER of circular-arc graphs](sat-dec-poly-many-one-red-domatic-number.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Domatic Number Circular Arc Dec](domatic-number-circular-arc-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMATIC NUMBER of circular-arc graphs belongs to NP](domatic-number-circular-arc-mem-np.md)
- [SAT reduces to DOMATIC NUMBER of circular-arc graphs](sat-dec-poly-many-one-red-domatic-number.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT3] DOMATIC NUMBER.
- M. A. Bonuccelli, "Dominating sets and domatic number of circular arc graphs", Discrete Applied Mathematics 12 (1985), 203-213, doi:10.1016/0166-218X(85)90025-3.
- A. Sprague, "NP-completeness of the domatic number problem on circular arc graphs", Proceedings of the 37th Annual ACM Southeast Regional Conference (1999), doi:10.1145/306363.306416.
