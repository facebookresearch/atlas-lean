# SIMULTANEOUS DIVISIBILITY OF LINEAR POLYNOMIALS is NP-complete for every fixed number `n ≥ 5` of divisibilities

For every `n : ℕ` with `5 ≤ n`, the decision problem [SIMULTANEOUS DIVISIBILITY OF LINEAR POLYNOMIALS](simultaneous-divisibility-fixed-ndec.md) at `n` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMULTANEOUS DIVISIBILITY OF LINEAR POLYNOMIALS belongs to NP for every fixed number `n ≥ 5` of divisibilities](simultaneous-divisibility-fixed-n-mem-np.md), and [SAT reduces to SIMULTANEOUS DIVISIBILITY OF LINEAR POLYNOMIALS for every fixed number `n ≥ 5` of divisibilities](sat-dec-poly-many-one-red-simultaneous-d-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Simultaneous Divisibility Fixed NDec](simultaneous-divisibility-fixed-ndec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIMULTANEOUS DIVISIBILITY OF LINEAR POLYNOMIALS belongs to NP for every fixed number `n ≥ 5` of divisibilities](simultaneous-divisibility-fixed-n-mem-np.md)
- [SAT reduces to SIMULTANEOUS DIVISIBILITY OF LINEAR POLYNOMIALS for every fixed number `n ≥ 5` of divisibilities](sat-dec-poly-many-one-red-simultaneous-d-2.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN3] SIMULTANEOUS DIVISIBILITY OF LINEAR POLYNOMIALS, p. 249 ("Reference: [Lipshitz, 1977], [Lipshitz, 1978]. Transformation from QUADRATIC DIOPHANTINE EQUATIONS. Comment: Not known to be in NP, but belongs to NP for any fixed n. NP-complete for any fixed n ≥ 5.").
- L. Lipshitz, "The Diophantine problem for addition and divisibility", Transactions of the American Mathematical Society 235 (1978), 271-283, doi:10.1090/S0002-9947-1978-0469886-1.
