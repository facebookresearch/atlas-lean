# MASTERMIND SATISFIABILITY is NP-complete

The decision problem [MASTERMIND SATISFIABILITY](mastermind-satisfiability-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MASTERMIND SATISFIABILITY belongs to NP](mastermind-satisfiability-mem-np.md), and [SAT reduces to MASTERMIND SATISFIABILITY](sat-dec-poly-many-one-red-mastermind-sat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Mastermind Satisfiability Dec](mastermind-satisfiability-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MASTERMIND SATISFIABILITY belongs to NP](mastermind-satisfiability-mem-np.md)
- [SAT reduces to MASTERMIND SATISFIABILITY](sat-dec-poly-many-one-red-mastermind-sat.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Stuckman and Zhang (2006), Theorem 2.1 (membership: a code is checked against every guess; hardness: a reduction from VERTEX COVER).
