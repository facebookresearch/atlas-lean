# CAPACITATED ARC ROUTING is NP-complete

The CAPACITATED ARC ROUTING decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CAPACITATED ARC ROUTING belongs to NP](capacitated-arc-routing-mem-np.md), and [SAT reduces to CAPACITATED ARC ROUTING](sat-dec-poly-many-one-red-capacitated-ar.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CAPACITATED ARC ROUTING as a decision problem](capacitated-arc-routing-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CAPACITATED ARC ROUTING belongs to NP](capacitated-arc-routing-mem-np.md)
- [SAT reduces to CAPACITATED ARC ROUTING](sat-dec-poly-many-one-red-capacitated-ar.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- B. L. Golden and R. T. Wong, "Capacitated arc routing problems", Networks 11 (1981), 305-315, doi:10.1002/net.3230110308 (introduces the problem and shows it NP-hard).
- R. van Bevern, S. Hartung, A. Nichterlein, and M. Sorge, "Constant-factor approximations for Capacitated Arc Routing without triangle inequality", Operations Research Letters 42 (2014), 290-292, doi:10.1016/j.orl.2014.05.002, arXiv:1404.3660 (the problem statement used here).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND27] RURAL POSTMAN (the special case with unbounded capacity; J. K. Lenstra and A. H. G. Rinnooy Kan, Networks 6 (1976), 273-280).
