# GOOD SIMULTANEOUS DIOPHANTINE APPROXIMATION is NP-complete

The decision problem [GOOD SIMULTANEOUS DIOPHANTINE APPROXIMATION](simultaneous-diophantine-approximation-d.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GOOD SIMULTANEOUS DIOPHANTINE APPROXIMATION belongs to NP](simultaneous-diophantine-approximation-m.md), and [SAT reduces to GOOD SIMULTANEOUS DIOPHANTINE APPROXIMATION](sat-dec-poly-many-one-red-simultaneous-d.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Simultaneous Diophantine Approximation Dec](simultaneous-diophantine-approximation-d.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GOOD SIMULTANEOUS DIOPHANTINE APPROXIMATION belongs to NP](simultaneous-diophantine-approximation-m.md)
- [SAT reduces to GOOD SIMULTANEOUS DIOPHANTINE APPROXIMATION](sat-dec-poly-many-one-red-simultaneous-d.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. C. Lagarias, "The computational complexity of simultaneous Diophantine approximation problems", SIAM Journal on Computing 14 (1985), 196-209, doi:10.1137/0214016.
- F. Eisenbrand and T. Rothvoß, "Recent hardness results for periodic uni-processor scheduling", Dagstuhl Seminar Proceedings 10071, Scheduling (2010), Section 2, problem (1).
