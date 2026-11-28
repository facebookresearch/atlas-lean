# PROBABILISTIC SATISFIABILITY is NP-complete

The decision problem [PROBABILISTIC SATISFIABILITY](probabilistic-satisfiability-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PROBABILISTIC SATISFIABILITY belongs to NP](probabilistic-satisfiability-mem-np.md), and [SAT reduces to PROBABILISTIC SATISFIABILITY](sat-dec-poly-many-one-red-probabilistic.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Probabilistic Satisfiability Dec](probabilistic-satisfiability-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PROBABILISTIC SATISFIABILITY belongs to NP](probabilistic-satisfiability-mem-np.md)
- [SAT reduces to PROBABILISTIC SATISFIABILITY](sat-dec-poly-many-one-red-probabilistic.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Georgakopoulos, Kavvadias and Papadimitriou (1988); Finger and De Bona (2010), Section 2.
