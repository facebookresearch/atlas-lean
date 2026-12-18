# Finite-class convergence of a consistent ICE learner

Let $\mathcal H$ be a finite set of hypotheses for an ICE target, and let $D_*$ be the **nonempty** subset of correct hypotheses. For an accumulated sample $S$, write $V(S)=\{H\in\mathcal H\mid H\text{ is consistent with }S\}$. Start at the empty sample. At each round choose any $H\in V(S)$. Stop on acceptance; otherwise add one legal teacher observation to $S$ and continue.

Every sequence of legal choices reaches acceptance. There are at most $|\mathcal H|-|D_*|$ rejections and at most $|\mathcal H|-|D_*|+1$ proposals counting the accepted one. In particular, if every hypothesis is correct, the first proposal is accepted. This bounds rounds, not the cost of deciding correctness or finding a consistent hypothesis.

## Depends on

- [ICE samples and consistency](ice-sample.md)
- [ICE feedback for an incorrect invariant](teacher.md)

## Proof depends on

- [ICE feedback for an incorrect invariant](teacher.md): if $S'$ follows rejection of $H$, accumulating rather than replacing observations gives $D_*\subseteq V(S')\subseteq V(S)\setminus\{H\}$. Thus a next proposal always exists, and the natural-number measure $|V(S)\setminus D_*|$ strictly decreases on rejection. At measure zero every remaining choice is accepted.
- [Soundness and termination of counterexample-guided inductive synthesis](../soundness-and-termination-of-counterexample.md): the generic example type can be the disjoint union of **target** positive states, target negative states and target implication pairs. A hypothesis passes a tagged example if it contains its positive state, excludes its negative state, or respects its directed implication. Universal validity over this type is then exactly target correctness; quantifying instead over *all* states as positive examples would change the problem.

## Sources

- Pranav Garg, Christof Löding, P. Madhusudan and Daniel Neider, [*ICE: A Robust Framework for Learning Invariants*](https://madhu.cs.illinois.edu/CAV14ice.pdf), CAV 2014, §3, “Convergence”, Lemma 1, restricted to realizable targets.
