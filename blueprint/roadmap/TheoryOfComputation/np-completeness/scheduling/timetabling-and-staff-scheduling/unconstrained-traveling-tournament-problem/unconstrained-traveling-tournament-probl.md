# UNCONSTRAINED TRAVELING TOURNAMENT PROBLEM is NP-complete

NP-hardness: Bhattacharyya
(2016), Theorem 1.1. Membership in NP: a schedule (`2(n - 1)` rounds of `n` opponents and
home/away flags) is a certificate of polynomial size whose conditions and total travel distance
are checked in polynomial time.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNCONSTRAINED TRAVELING TOURNAMENT PROBLEM belongs to NP](unconstrained-traveling-tournament-mem-n.md), and [SAT reduces to UNCONSTRAINED TRAVELING TOURNAMENT PROBLEM](sat-dec-poly-many-one-red-unconstrained.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Unconstrained Traveling Tournament Dec](unconstrained-traveling-tournament-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNCONSTRAINED TRAVELING TOURNAMENT PROBLEM belongs to NP](unconstrained-traveling-tournament-mem-n.md)
- [SAT reduces to UNCONSTRAINED TRAVELING TOURNAMENT PROBLEM](sat-dec-poly-many-one-red-unconstrained.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
