# Evidence monotonicity suffices in economic environments

In an environment with evidence with at least three agents ($n \ge 3$) that is economic, every evidence-monotonic social choice function $f$ is implementable in pure-strategy Nash equilibrium, with only least-cost evidence submitted in every equilibrium. Together with the necessity of evidence monotonicity, a social choice function is implementable in such an environment if and only if it is evidence-monotonic.

## Proof sketch

Fix $e^*$ witnessing evidence monotonicity and let each $M_i = \Theta \times A \times \mathbb{N}$. If all agents send the same $(\theta, f(\theta), k)$ and submit $e^*(\theta)$, the outcome is $f(\theta)$. If all but one agent $i$ do so, $i$ obtains his requested outcome $a$ when $U_i(f(\theta),e^*_i(\theta),\theta) \ge U_i(a,e_i,\theta)$ and $f(\theta)$ otherwise. In every other case the agent naming the largest integer, the lowest index breaking ties, gets his requested outcome. Truthful reports are an equilibrium in every state. The economic condition excludes equilibria in the last two cases, since at least two agents could profitably win the integer game, and evidence monotonicity forces unanimous equilibria at a false state to yield the true $f(\theta')$ with least-cost evidence.

## Depends on

- [Mechanisms with evidence and Nash implementation](mechanisms-with-evidence-and-nash-implementation.md)
- [Evidence monotonicity](evidence-monotonicity.md)

## Proof depends on

- [Implementable social choice functions are evidence-monotonic](implementable-social-choice-functions-are-evidence-monotonic.md)

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 3, Definition 5 and Theorem 2 with its proof (pp. 334–336).
