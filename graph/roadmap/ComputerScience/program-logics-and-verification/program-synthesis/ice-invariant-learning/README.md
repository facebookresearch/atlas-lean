# Learning inductive invariants from implication examples

An ICE sample records states that a hypothesis must include, states it must exclude, and pairs for which including the first state requires including the second. These are observations about an inductive set, not a list of reachable states.

## Idea

If a proposed invariant contains the source of a transition but not its destination, neither endpoint need be reachable. Labelling one endpoint positive or negative can exclude a valid invariant. The implication rules out that hypothesis without choosing which endpoint to relabel.

## Statements

- [ICE samples and consistency](ice-sample.md)
- [ICE feedback for an incorrect invariant](teacher.md)
- [Finite-class convergence of a consistent ICE learner](finite-convergence.md)
