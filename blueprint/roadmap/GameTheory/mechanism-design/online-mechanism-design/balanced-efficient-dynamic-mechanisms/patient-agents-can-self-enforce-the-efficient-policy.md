# Patient agents can self-enforce the efficient policy

In the *decentralized game*, decisions and payments are made by the agents themselves: after reports and the public state, each agent $i$ chooses its own action $x^i \in X^i$, where $X = \prod_i X^i$, and the payments it makes. In [the dynamic model](dynamic-mechanisms-and-the-team-mechanism.md) suppose values are private and types independent, $\Theta$ and $X$ are finite, $\chi^*$ is efficient for every discount factor close enough to $1$, the Markov chain induced by $\chi^*$ has a unique ergodic set and its invariant distribution gives positive expected total surplus, and some action profile $\hat x$ satisfies $u_i(x^i, \hat x^{-i}, \theta) = 0$ for all $i$, $\theta$ and $x^i$. Then there is $\delta^* < 1$ such that for all $\delta \in (\delta^*, 1)$ the policy $\chi^*$ can be sustained in a perfect Bayesian equilibrium of the decentralized game.

## Proof sketch

Under ergodicity the effect of the current state on expected future payoffs decays geometrically, so the [balanced team transfers](the-balanced-team-mechanism-is-efficient-and-budget-balanced.md) are bounded uniformly in the discount factor, while the value of continued cooperation grows as $\delta \to 1$. Deviations from prescribed actions or payments are punished by reverting to the stage equilibrium in which all agents play $\hat x$ and pay nothing.

## Depends on

- [Dynamic mechanisms and the team mechanism](dynamic-mechanisms-and-the-team-mechanism.md)

## Proof depends on

- [The balanced team mechanism is efficient and budget-balanced](the-balanced-team-mechanism-is-efficient-and-budget-balanced.md)

## Sources

- Susan Athey and Ilya Segal, "An Efficient Dynamic Mechanism", Econometrica 81(6) (2013), 2463–2485, doi:10.3982/ECTA6995, Section 7, Proposition 4, and Appendix B, Lemma 5 (pp. 2475–2477, 2479–2483).
