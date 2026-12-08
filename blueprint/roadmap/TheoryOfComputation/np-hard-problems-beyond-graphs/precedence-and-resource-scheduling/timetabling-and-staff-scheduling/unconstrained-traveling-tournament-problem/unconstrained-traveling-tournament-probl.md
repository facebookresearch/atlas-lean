# UNCONSTRAINED TRAVELING TOURNAMENT PROBLEM is NP-complete

The decision problem [UNCONSTRAINED TRAVELING TOURNAMENT PROBLEM](unconstrained-traveling-tournament-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction. An instance gives an even number $n \ge 2$ of teams, an $n \times n$ matrix $D$ of distances between their home venues (symmetric, zero diagonal, triangle inequality; distinct teams may be at distance 0) and an integer $K$; the question is whether there is a double round robin league schedule of the $n$ teams ($2(n - 1)$ rounds; in every round each team plays exactly one match, at home or away, and each team plays every other team twice, once at home and once away, with no bound on consecutive home or away matches) whose total distance traveled by all the teams is at most $K$.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNCONSTRAINED TRAVELING TOURNAMENT PROBLEM belongs to NP](unconstrained-traveling-tournament-mem-n.md), and [SAT reduces to UNCONSTRAINED TRAVELING TOURNAMENT PROBLEM](sat-dec-poly-many-one-red-unconstrained.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Unconstrained Traveling Tournament Dec](unconstrained-traveling-tournament-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNCONSTRAINED TRAVELING TOURNAMENT PROBLEM belongs to NP](unconstrained-traveling-tournament-mem-n.md)
- [SAT reduces to UNCONSTRAINED TRAVELING TOURNAMENT PROBLEM](sat-dec-poly-many-one-red-unconstrained.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- R. Bhattacharyya, "Complexity of the unconstrained traveling tournament problem", Operations Research Letters 44(5) (2016), 649-654, doi:10.1016/j.orl.2016.07.011, Theorem 1.1 (NP-hardness).
