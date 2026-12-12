# The optimal observability problem for POMDPs is undecidable

Given a Markov decision process, a budget of observations and a reward threshold, it is undecidable whether some observation function with at most that many observations turns it into a partially observable process whose minimal expected reward stays within the threshold. Restricted to positional strategies the problem becomes decidable.

For MDPs $M$, observation functions and the [minimal expected reward](minimal-expected-reward-of-a-pomdp.md) $\mathrm{MinExpRew}$ of a POMDP as defined there, the *optimal observability problem* (OOP) asks, given $M$, a budget $B \in \mathbb{N}_{\ge 1}$ and a threshold $\tau \in \mathbb{Q}_{\ge 0}$, whether there is an observation function with $|O| \le B$ such that $\mathrm{MinExpRew}(M[\mathit{obs}]) \le \tau$. As an input to an algorithm, the transition probabilities and rewards of $M$ are rational numbers.

**Theorem (Konsta, Lluch Lafuente and Matheja).** The optimal observability problem is undecidable.

The same paper shows that the problem is NP-complete when strategies are restricted to positional deterministic ones, and decidable in PSPACE for positional randomized strategies.

## Depends on

- [Minimal expected reward of a POMDP](minimal-expected-reward-of-a-pomdp.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Policy existence for POMDPs is undecidable](pomdp-policy-existence-is-undecidable.md)
- [Policy existence reduces to optimal observability](policy-existence-reduces-to-optimal-observability.md)

## Sources

- Alyzia-Maria Konsta, Alberto Lluch Lafuente and Christoph Matheja, "What Should Be Observed for Optimal Reward in POMDPs?", Computer Aided Verification (CAV 2024), Lecture Notes in Computer Science, pp. 373–394, 2024, <https://doi.org/10.1007/978-3-031-65633-0_17>; read in arXiv:2405.10768v2, <https://arxiv.org/abs/2405.10768v2>: Definition 6 (the optimal observability problem) and Theorem 1 of Section 3, and Theorem 2 (NP-completeness) and Theorem 4 (positional randomized strategies, decidable in ETR and hence in PSPACE) of Section 4.
