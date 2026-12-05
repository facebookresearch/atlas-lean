# Finite-class convergence of a consistent ICE learner

Suppose the class $\mathcal H$ is finite and contains a correct hypothesis for the target. Start with an empty sample. In each round the learner proposes a member of $\mathcal H$ consistent with **all** accumulated observations. An exact teacher accepts a correct hypothesis and otherwise returns a target witness violated by the proposal. Then the learner receives an acceptance in finitely many rounds for every permissible choice of witnesses. This is not a termination result for infinite hypothesis classes or inconclusive verification oracles.

## Depends on

- [ICE samples and consistency](ice-sample.md)
- [ICE feedback for an incorrect invariant](teacher.md)

## Proof depends on

- [Soundness and termination of counterexample-guided inductive synthesis](../soundness-and-termination-of-counterexample.md): use the same finite elimination argument, with an observation tagged as positive, negative or implication. A refuted concept cannot be proposed again; a correct one remains consistent.

## Sources

- Pranav Garg, Christof Löding, P. Madhusudan and Daniel Neider, [*ICE: A Robust Framework for Learning Invariants*](https://madhu.cs.illinois.edu/CAV14ice.pdf), CAV 2014, §3, “Convergence”, Lemma 1, restricted to realizable targets.
