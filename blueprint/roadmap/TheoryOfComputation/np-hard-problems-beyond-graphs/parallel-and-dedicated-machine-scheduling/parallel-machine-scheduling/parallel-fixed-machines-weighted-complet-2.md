# WEIGHTED COMPLETION TIME ON m PARALLEL MACHINES is NP-complete

For every natural number $m_0 \ge 2$, the decision problem WEIGHTED COMPLETION TIME ON $m$ PARALLEL MACHINES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP for every fixed number `m ≥ 2` of processors (`Pm||Σw_iC_i`)](part-01/parallel-fixed-machines-weighted-complet-2-2.md), and [SAT reduces to SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME for every fixed number `m ≥ 2` of processors (`Pm||Σw_iC_i`)](part-01/sat-dec-poly-many-one-red-parallel-fixed-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [WEIGHTED COMPLETION TIME ON m PARALLEL MACHINES as a decision problem](parallel-fixed-machines-weighted-complet.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP for every fixed number `m ≥ 2` of processors (`Pm||Σw_iC_i`)](part-01/parallel-fixed-machines-weighted-complet-2-2.md)
- [SAT reduces to SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME for every fixed number `m ≥ 2` of processors (`Pm||Σw_iC_i`)](part-01/sat-dec-poly-many-one-red-parallel-fixed-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X (Theorem 3(b) for `m = 2`, Theorem 1(c) for `m ≥ 2`).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS13], comment.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück (`Pm||Σw_iC_i`, maximal pseudo-polynomially solvable; `P2||Σw_iC_i` NP-hard).
