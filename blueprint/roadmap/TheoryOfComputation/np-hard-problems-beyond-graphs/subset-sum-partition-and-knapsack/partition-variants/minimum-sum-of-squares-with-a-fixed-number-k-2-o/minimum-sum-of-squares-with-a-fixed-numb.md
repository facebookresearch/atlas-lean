# MINIMUM SUM OF SQUARES with a fixed number `K ≥ 2` of sets is NP-complete

For every `K : ℕ` with `2 ≤ K`, the decision problem [MINIMUM SUM OF SQUARES with a fixed number `K ≥ 2` of sets](minimum-sum-of-squares-fixed-kdec.md) at `K` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM SUM OF SQUARES with a fixed number `K ≥ 2` of sets belongs to NP](minimum-sum-of-squares-fixed-k-mem-np.md), and [SAT reduces to MINIMUM SUM OF SQUARES with a fixed number `K ≥ 2` of sets](sat-dec-poly-many-one-red-minimum-sum-of-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum Sum Of Squares Fixed KDec](minimum-sum-of-squares-fixed-kdec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM SUM OF SQUARES with a fixed number `K ≥ 2` of sets belongs to NP](minimum-sum-of-squares-fixed-k-mem-np.md)
- [SAT reduces to MINIMUM SUM OF SQUARES with a fixed number `K ≥ 2` of sets](sat-dec-poly-many-one-red-minimum-sum-of-2.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SP19] MINIMUM SUM OF SQUARES, p. 225 ("Reference: Transformation from PARTITION or 3-PARTITION. Comment: [...] NP-complete in the ordinary sense and solvable in pseudo-polynomial time for any fixed K.").
