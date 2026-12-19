# Restricting action spaces turns ex-post Nash equilibria into dominant strategies

Let agent $i$ of a set $I$ of agents have a set $\Theta_i$ of types and a set $X_i$ of actions, let $g : \prod_i X_i \to O$ map action profiles to outcomes, and let $u_i(\theta_i, o)$ be private-value utilities. Let $s$ be an [ex-post Nash equilibrium](game-with-incomplete-information-dominant-strategy-and-ex-post-nash-equilibria.md) of this game with incomplete information. Restrict the actions of each agent $i$ to the range $\{s_i(\theta_i) : \theta_i \in \Theta_i\}$ of its strategy, and play $g$ on the restricted action profiles. Then the strategies $\theta_i \mapsto s_i(\theta_i)$, with values in these ranges, form a [dominant-strategy profile](../revelation-principle/is-dominant-strategy-profile.md) of the restricted game.

## Sources

- Noam Nisan, "Introduction to Mechanism Design (for Computer Scientists)", Chapter 9 of *Algorithmic Game Theory*, Cambridge University Press, 2007, Proposition 9.23 (Proposition 1.23 in the author's preprint).
