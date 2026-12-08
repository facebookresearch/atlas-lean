# MASTERMIND SATISFIABILITY is NP-complete

The decision problem MASTERMIND SATISFIABILITY belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MASTERMIND SATISFIABILITY belongs to NP](mastermind-satisfiability-mem-np.md), and [SAT reduces to MASTERMIND SATISFIABILITY](sat-dec-poly-many-one-red-mastermind-sat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Mastermind Satisfiability Dec](mastermind-satisfiability-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MASTERMIND SATISFIABILITY belongs to NP](mastermind-satisfiability-mem-np.md)
- [SAT reduces to MASTERMIND SATISFIABILITY](sat-dec-poly-many-one-red-mastermind-sat.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Stuckman and G.-Q. Zhang, "Mastermind is NP-complete", INFOCOMP Journal of Computer Science 5(2) (2006), 25-28, arXiv:cs/0512049 (Definition 2.1, Section 2.1, Theorem 2.1).
