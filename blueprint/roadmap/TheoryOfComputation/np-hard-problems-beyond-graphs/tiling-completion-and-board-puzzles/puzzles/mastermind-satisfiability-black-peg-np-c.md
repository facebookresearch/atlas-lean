# BLACK-PEG MASTERMIND SATISFIABILITY is NP-complete

The decision problem BLACK-PEG MASTERMIND SATISFIABILITY belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MASTERMIND SATISFIABILITY with black-peg results belongs to NP](mastermind-satisfiability-black-peg-mem.md), and [SAT reduces to MASTERMIND SATISFIABILITY with black-peg results](sat-dec-poly-many-one-red-mastermind-sat-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Mastermind Satisfiability Black Peg Dec](mastermind-satisfiability-black-peg-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MASTERMIND SATISFIABILITY with black-peg results belongs to NP](mastermind-satisfiability-black-peg-mem.md)
- [SAT reduces to MASTERMIND SATISFIABILITY with black-peg results](sat-dec-poly-many-one-red-mastermind-sat-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. T. Goodrich, "On the algorithmic complexity of the Mastermind game with black-peg results", Information Processing Letters 109(13) (2009), 675-678, doi:10.1016/j.ipl.2009.02.021, arXiv:0904.4911 (Section 2, Theorem 1).
