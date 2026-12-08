# EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors is NP-complete

For every `m : ℕ` with `2 ≤ m`, the decision problem [EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors](expected-retrieval-cost-fixed-sectors-de.md) at `m` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors belongs to NP](expected-retrieval-cost-fixed-sectors-me.md), and [SAT reduces to EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors](sat-dec-poly-many-one-red-expected-retri.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Expected Retrieval Cost Fixed Sectors Dec](expected-retrieval-cost-fixed-sectors-de.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors belongs to NP](expected-retrieval-cost-fixed-sectors-me.md)
- [SAT reduces to EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors](sat-dec-poly-many-one-red-expected-retri.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR4] EXPECTED RETRIEVAL COST, p. 227, comment: "NP-complete and solvable in pseudo-polynomial time for each fixed m ≥ 2".
- R. A. Cody and E. G. Coffman, Jr., "Record allocation for minimizing expected retrieval costs on drum-like storage devices", Journal of the ACM 23 (1976), 103-115, doi:10.1145/321921.321933.
- Garey and Johnson (1979), problem [SP19] MINIMUM SUM OF SQUARES, p. 225, comment: "NP-complete in the ordinary sense and solvable in pseudo-polynomial time for any fixed K".
