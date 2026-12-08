# ACHROMATIC NUMBER OF INTERVAL GRAPHS is NP-complete

The ACHROMATIC NUMBER OF INTERVAL GRAPHS decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ACHROMATIC NUMBER OF INTERVAL GRAPHS belongs to NP](achromatic-number-interval-graphs-mem-np.md), and [SAT reduces to ACHROMATIC NUMBER OF INTERVAL GRAPHS](sat-dec-poly-many-one-red-achromatic-num-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ACHROMATIC NUMBER OF INTERVAL GRAPHS as a decision problem](achromatic-number-interval-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ACHROMATIC NUMBER OF INTERVAL GRAPHS belongs to NP](achromatic-number-interval-graphs-mem-np.md)
- [SAT reduces to ACHROMATIC NUMBER OF INTERVAL GRAPHS](sat-dec-poly-many-one-red-achromatic-num-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT5] ACHROMATIC NUMBER.
- H. L. Bodlaender, "Achromatic number is NP-complete for cographs and interval graphs", *Information Processing Letters* 31 (1989), 135-138, doi:10.1016/0020-0190(89)90221-4.
