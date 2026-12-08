# DETERMINISTIC MECHANISM DESIGN WITH DOMINANT STRATEGIES (two agents) is NP-complete

The decision problem [DETERMINISTIC MECHANISM DESIGN WITH DOMINANT STRATEGIES (two agents)](deterministic-mechanism-design-dominant-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DETERMINISTIC MECHANISM DESIGN WITH DOMINANT STRATEGIES (two agents) belongs to NP](deterministic-mechanism-design-dominant-4.md), and [SAT reduces to DETERMINISTIC MECHANISM DESIGN WITH DOMINANT STRATEGIES (two agents)](sat-dec-poly-many-one-red-deterministic.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Deterministic Mechanism Design Dominant Strategies Dec](deterministic-mechanism-design-dominant-3.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DETERMINISTIC MECHANISM DESIGN WITH DOMINANT STRATEGIES (two agents) belongs to NP](deterministic-mechanism-design-dominant-4.md)
- [SAT reduces to DETERMINISTIC MECHANISM DESIGN WITH DOMINANT STRATEGIES (two agents)](sat-dec-poly-many-one-red-deterministic.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. Conitzer and T. Sandholm, "Complexity of mechanism design", Proceedings of the Eighteenth Conference on Uncertainty in Artificial Intelligence (UAI 2002), 103-110, arXiv:cs/0205075, Definitions 1-3 and 5, Theorem 1.
