# COST-PARAMETRIC LINEAR PROGRAMMING is NP-complete for every fixed `q > 0`

For every `q : ℚ` with `0 < q`, the decision problem [COST-PARAMETRIC LINEAR PROGRAMMING](cost-parametric-linear-programming-fixed.md) at `q` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COST-PARAMETRIC LINEAR PROGRAMMING belongs to NP for every fixed `q > 0`](cost-parametric-linear-programming-fixed-2.md), and [SAT reduces to COST-PARAMETRIC LINEAR PROGRAMMING for every fixed `q > 0`](sat-dec-poly-many-one-red-cost-parametri.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Cost Parametric Linear Programming Fixed QDec](cost-parametric-linear-programming-fixed.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COST-PARAMETRIC LINEAR PROGRAMMING belongs to NP for every fixed `q > 0`](cost-parametric-linear-programming-fixed-2.md)
- [SAT reduces to COST-PARAMETRIC LINEAR PROGRAMMING for every fixed `q > 0`](sat-dec-poly-many-one-red-cost-parametri.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP3] COST-PARAMETRIC LINEAR PROGRAMMING, p. 245 ("Reference: [Jeroslow, 1976]. Transformation from 3SAT. Comment: Remains NP-complete for any fixed q > 0."), crediting R. G. Jeroslow, "Bracketing discrete problems by two problems of linear optimization", Proceedings of the First Symposium on Operations Research (Heidelberg), Verlag Anton Hain, Meisenheim (1976), 205-216.
