# PLANSAT is in PSPACE

The decision problem [PLANSAT](plansat-as-a-decision-problem.md), which asks whether a well-formed propositional STRIPS task has a plan, belongs to the class [PSPACE](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md) of decision problems decided by deterministic multi-tape Turing machines in polynomial space.

## Depends on

- [PLANSAT as a decision problem](plansat-as-a-decision-problem.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [STRIPS plan existence equals strict goal reachability](../propositional-strips-semantics/plan-exists-iff-goal-reachable.md)
- [The complexity class NPSPACE](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/npspace.md)
- [Savitch's theorem: NPSPACE = PSPACE](../../../TheoryOfComputation/complexity-classes/savitch.md)

## Proof outline

Bylander shows that PLANSAT is in NPSPACE and applies Savitch's theorem. By [planning as search](../propositional-strips-semantics/plan-exists-iff-goal-reachable.md), a task has a plan exactly when a goal state can be reached from the initial state by applying applicable operators of the task one at a time. Every state reached in this way is a subset of the set of the $n$ atoms occurring in the task, so there are at most $2^n$ such states, and if a goal state is reachable at all, it is reachable in fewer than $2^n$ steps: a sequence that visits some state twice can be shortened by removing the loop between the two visits. A nondeterministic machine therefore checks that its input decodes to a well-formed task and then chooses applicable operators one at a time, storing only the current state and the number of steps taken, which it keeps below $2^n$. This places PLANSAT in [NPSPACE](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/npspace.md), and [Savitch's theorem](../../../TheoryOfComputation/complexity-classes/savitch.md) gives NPSPACE $=$ PSPACE.

## Sources

- T. Bylander, *The computational complexity of propositional STRIPS planning*, Artificial Intelligence 69 (1994) 165–204, <https://doi.org/10.1016/0004-3702(94)90081-7>; read in the author's accepted manuscript of 7 March 1994, marked "to appear in Artificial Intelligence", <https://ai.dmi.unibas.ch/_files/teaching/hs20/po/misc/bylander-aij1994.pdf>, whose numbering is used: Theorem 3.1, first paragraph of its proof (PLANSAT is in NPSPACE because a shortest solution has fewer than $2^n$ operators for $n$ conditions, and NPSPACE $=$ PSPACE).
