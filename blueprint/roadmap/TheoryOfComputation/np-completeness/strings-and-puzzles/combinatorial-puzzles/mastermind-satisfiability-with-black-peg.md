# MASTERMIND SATISFIABILITY with black-peg results is NP-complete

The decision problem [MASTERMIND SATISFIABILITY with black-peg results](mastermind-satisfiability-black-peg-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MASTERMIND SATISFIABILITY with black-peg results belongs to NP](mastermind-satisfiability-black-peg-mem.md), and [SAT reduces to MASTERMIND SATISFIABILITY with black-peg results](sat-dec-poly-many-one-red-mastermind-sat-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Mastermind Satisfiability Black Peg Dec](mastermind-satisfiability-black-peg-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MASTERMIND SATISFIABILITY with black-peg results belongs to NP](mastermind-satisfiability-black-peg-mem.md)
- [SAT reduces to MASTERMIND SATISFIABILITY with black-peg results](sat-dec-poly-many-one-red-mastermind-sat-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Goodrich (2009), Theorem 1 (membership: guess `V` and check every response; hardness: a reduction from 3-DIMENSIONAL MATCHING).
