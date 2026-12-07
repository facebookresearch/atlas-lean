# DOMINATING SET ON COTRAPEZOID GRAPHS is NP-complete

The decision problem DOMINATING SET ON COTRAPEZOID GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING SET for co-trapezoid graphs belongs to NP](dominating-set-co-trapezoid-graphs-mem-n.md), and [SAT reduces to DOMINATING SET for co-trapezoid graphs](sat-dec-poly-many-one-red-dominating-set-6.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING SET ON COTRAPEZOID GRAPHS as a decision problem](dominating-set-co-trapezoid-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING SET for co-trapezoid graphs belongs to NP](dominating-set-co-trapezoid-graphs-mem-n.md)
- [SAT reduces to DOMINATING SET for co-trapezoid graphs](sat-dec-poly-many-one-red-dominating-set-6.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. M. Keil and P. Belleville, "Dominating the complements of bounded tolerance graphs and the complements of trapezoid graphs", Discrete Applied Mathematics 140(1-3) (2004), 73-89, doi:10.1016/j.dam.2003.04.004.
- I. Dagan, M. C. Golumbic and R. Y. Pinter, "Trapezoid graphs and their coloring", Discrete Applied Mathematics 21 (1988), 35-46, doi:10.1016/0166-218X(88)90032-7 (trapezoid graphs).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET.
