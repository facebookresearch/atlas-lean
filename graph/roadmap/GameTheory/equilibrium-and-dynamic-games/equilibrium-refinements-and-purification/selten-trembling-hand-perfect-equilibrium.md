# Selten's trembling-hand perfect equilibrium existence theorem

Subgame perfection rules out non-credible threats only in proper subgames. Selten (1975) proposed a stronger requirement: an equilibrium should survive the possibility that every player, at every information set, chooses each action with some small positive probability by mistake. He proved that equilibria with this property, the perfect equilibria, exist in every finite extensive game with perfect recall and are always subgame perfect.

## Statement

Let $\Gamma$ be a finite extensive game with perfect recall. A behavior strategy profile $b$ is a perfect equilibrium of $\Gamma$ if there are perturbations $\eta^k$ of $\Gamma$ with $\max_a\eta^k(a)\to 0$ and equilibria $b^k$ of the perturbed games $(\Gamma,\eta^k)$ such that $b^k\to b$.

1. **Perturbed games.** For every perturbation $\eta$, the perturbed game $(\Gamma,\eta)$ has an equilibrium, and every equilibrium of $(\Gamma,\eta)$ is completely mixed.
2. **Existence.** $\Gamma$ has at least one perfect equilibrium.
3. **Subgame perfection.** Every perfect equilibrium of $\Gamma$ is a subgame perfect equilibrium of $\Gamma$; in particular it is a Nash equilibrium of $\Gamma$.

## Depends on

- [Extensive-form assessments and perturbations](extensive-form-assessments-and-perturbations.md)
- [Existence of mixed Nash equilibria in finite games](../../noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)

## Proof depends on

- [Kakutani fixed point theorem](../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)
- [Existence of mixed Nash equilibria in finite games](../../noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)
- [Extensive-form assessments and perturbations](extensive-form-assessments-and-perturbations.md)

## Expansion

- Perturbed games: the admissible local strategies at each information set form a nonempty compact convex polytope, and the payoff of each agent is continuous and linear in that agent's own local strategy; apply Kakutani's theorem to the agents' best-reply correspondence.
- Existence: the behavior strategy profiles form a compact set, so equilibria of $(\Gamma,\eta^k)$ for $\eta^k\to 0$ have a convergent subsequence.
- Limit property: since every node is reached with positive probability in a perturbed game, a local action that is not a best reply at its information set receives only its minimum probability; pass to the limit to obtain local optimality at every information set in every subgame.
- Use perfect recall to convert local optimality at every information set of a subgame into optimality against all behavior strategies of the subgame.

## Sources

- Reinhard Selten, "Reexamination of the perfectness concept for equilibrium points in extensive games", *International Journal of Game Theory* 4(1):25–55, 1975, [doi:10.1007/bf01766400](https://doi.org/10.1007/bf01766400).
