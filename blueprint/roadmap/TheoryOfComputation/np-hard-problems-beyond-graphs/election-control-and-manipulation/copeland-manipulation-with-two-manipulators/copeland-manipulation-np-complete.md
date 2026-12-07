# COPELAND^α MANIPULATION with two manipulators is NP-complete for every rational $\alpha$ with $0 < \alpha < 1$ and $\alpha \ne 1/2$

For every rational number $\alpha$ with $0 < \alpha < 1$ and $\alpha \ne 1/2$, the COPELAND^α MANIPULATION with two manipulators decision problem with tie value $\alpha$ belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COPELAND^α MANIPULATION with two manipulators belongs to NP for every rational `α` with `0 < α < 1` and `α ≠ 1/2`](copeland-manipulation-mem-np.md), and [SAT reduces to COPELAND^α MANIPULATION with two manipulators for every rational `α` with `0 < α < 1` and `α ≠ 1/2`](sat-dec-poly-many-one-red-copeland-manip.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COPELAND^α MANIPULATION with two manipulators as a decision problem](copeland-manipulation-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COPELAND^α MANIPULATION with two manipulators belongs to NP for every rational `α` with `0 < α < 1` and `α ≠ 1/2`](copeland-manipulation-mem-np.md)
- [SAT reduces to COPELAND^α MANIPULATION with two manipulators for every rational `α` with `0 < α < 1` and `α ≠ 1/2`](sat-dec-poly-many-one-red-copeland-manip.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Faliszewski, E. Hemaspaandra and H. Schnoor, "Copeland voting: ties matter", Proceedings of the 7th International Joint Conference on Autonomous Agents and Multiagent Systems (AAMAS 2008), 983-990 (Definition 2.1; the problem E-manipulation, Section 2; Theorem 3.1, proved by Lemmas 3.2 and 3.3 with two manipulative voters).
