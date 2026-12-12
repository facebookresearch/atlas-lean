# Roth–Vande Vate: random paths to stability

In the marriage model with arbitrary preferences, including unacceptable partners, from any matching there is a finite sequence of blocking-pair satisfactions reaching a stable matching, so random processes that satisfy blocking pairs with probabilities bounded away from zero converge to a stable matching with probability one.

**Theorem (Roth and Vande Vate, 1990).** Let $M$ and $W$ be finite sets of men and women, each agent having a strict preference over the agents of the other side together with remaining single. A matching $\mu$ pairs some men with some women, each agent having at most one partner. A man $m$ and a woman $w$ not matched to each other form a blocking pair if each prefers the other to his or her mate at $\mu$ (being single counting as a mate). In addition, an agent forms a blocking pair with himself or herself if he or she is matched to someone ranked below remaining single. A matching with no such self-blocking agent is individually rational, and a matching with no blocking pairs of either kind is stable. Satisfying a blocking pair $(m,w)$ produces the matching in which $m$ and $w$ are matched, their former mates (if any) are single, and all other agents keep their mates; satisfying a self-blocking pair makes that agent and his or her former mate single.

1. For every matching $\mu$ there is a finite sequence $\mu=\mu_1,\dots,\mu_k$ with $\mu_k$ stable such that each $\mu_{i+1}$ is obtained from $\mu_i$ by satisfying a blocking pair of $\mu_i$.
2. Consider a random process from an arbitrary matching that, at each step, satisfies one blocking pair of the current matching, chosen at random. Suppose that every blocking pair of the current matching is chosen with positive probability depending only on that matching, so that the process is a time-homogeneous Markov chain on the finite set of matchings. Then it reaches a stable matching with probability one. The conclusion still holds if the probabilities may vary over time, as long as the probability of choosing each blocking pair of the current matching is bounded away from zero.
3. From the matching in which every agent is single, every stable matching is reached by such a sequence, so each stable matching is reached by the random process with positive probability.

## Expansion

Starting from any matching, first satisfy self-blocking pairs until the matching is individually rational. The construction then maintains a set $A$ of agents such that the current matching restricted to $A$ has no blocking pair within $A$, starting from a blocking pair. When the current matching has a blocking pair joining an agent outside $A$ to agents of $A$, the outside agent is added to $A$ and matched with its most preferred blocking partner in $A$; the displacements this causes are resolved by a deferred-acceptance-like sequence of blocking pairs inside the enlarged set, which ends after finitely many steps with no blocking pair inside it. Since $A$ cannot exceed $M\cup W$, a stable matching is reached. For part 2, from every matching there is a path of positive probability, of length bounded by a constant depending only on the instance, to a stable matching. Stable matchings are absorbing, so a uniform positive lower bound on the probability of each step yields absorption with probability one. Part 3 follows by choosing the sequence that adds the pairs of a given stable matching one at a time from the all-single matching.

Key unstated prerequisites needed before this node is ready for formalization:

- finite-state Markov chains with absorbing states, and absorption under transition probabilities bounded away from zero
- blocking pairs including self-blocking agents, and the operation of satisfying a blocking pair
- the induction over the growing set $A$ that is stable within itself

## Depends on

- [Stable matching with singles](../rural-hospitals-theorem/is-stable-single.md)

## Proof depends on

- [Stable matching with singles](../rural-hospitals-theorem/is-stable-single.md)

## Sources

- Alvin E. Roth and John H. Vande Vate, "Random paths to stability in two-sided matching", Econometrica 58(6), 1990, pp. 1475–1480, [https://doi.org/10.2307/2938326](https://doi.org/10.2307/2938326) (definitions, the Theorem and its proof, the Corollary and footnote 8; Section 3 for reachability of every stable matching).
