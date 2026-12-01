# TRAVELING TOURNAMENT PROBLEM with maximum streak 3 is NP-complete

NP-hardness: Thielen
and Westphal (2011). Membership in NP: the schedule is a certificate of polynomial size, checked in
polynomial time (Chatterjee (2021), Lemma 2.2, for TTP-k).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TRAVELING TOURNAMENT PROBLEM with maximum streak 3 belongs to NP](traveling-tournament-three-mem-np.md), and [3SAT reduces to TRAVELING TOURNAMENT PROBLEM with maximum streak 3](sat3-dec-poly-many-one-red-traveling-tou.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Traveling Tournament Three Dec](traveling-tournament-three-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TRAVELING TOURNAMENT PROBLEM with maximum streak 3 belongs to NP](traveling-tournament-three-mem-np.md)
- [3SAT reduces to TRAVELING TOURNAMENT PROBLEM with maximum streak 3](sat3-dec-poly-many-one-red-traveling-tou.md)
- [3SAT is NP-complete](../../../satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
