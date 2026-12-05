# Existence of symmetric Markov perfect equilibrium in regularized dynamic oligopoly

Under finite industry state space, continuous private scrap and entry shocks, and unique investment maximizers, a symmetric pure-strategy cutoff Markov perfect equilibrium exists by Brouwer's fixed-point theorem.

Consider an [Ericson–Pakes dynamic industry game](ericson-pakes-dynamic-industry-game.md) with finite state space $\mathcal{S}$, discount factor $\beta \in (0, 1)$, bounded static profits $\pi$, strictly convex $C^1$ investment cost $c(x)$, and continuous bounded-support private scrap and entry shocks (yielding continuous [cutoff policies](dynamic-investment-cutoff-and-exit-monotonicity.md)). Assume further that the firm's continuation objective in investment $x$,

$$
x \mapsto -c(x) + \beta \mathbb{E}\bigl[\bar{V}(\omega', s'_{-i}) \mid \omega, s_{-i}, x, \sigma_{-i}\bigr],
$$

has a unique maximizer $x^*(\omega, s_{-i})$ for every bounded value vector $\bar{V}$ and rival policy $\sigma_{-i}$ (Doraszelski–Satterthwaite's unique-investment-choice assumption).

**Theorem (Doraszelski–Satterthwaite 2010, Proposition 5 and Theorem 1).** There exists a symmetric [Markov perfect equilibrium](markov-perfect-equilibrium-of-dynamic-oligopoly.md) $(\bar{V}^*, x^*, p^{\mathrm{stay}*}, p^{\mathrm{ent}*})$ in pure cutoff entry/exit strategies and pure investment strategies.

## Depends on

- [Ericson–Pakes dynamic oligopoly industry game](ericson-pakes-dynamic-industry-game.md)
- [Markov perfect equilibrium of a dynamic oligopoly](markov-perfect-equilibrium-of-dynamic-oligopoly.md)
- [Threshold cutoff characterization of exit and entry policies](dynamic-investment-cutoff-and-exit-monotonicity.md)

## Proof depends on

- [Markov perfect equilibrium of a dynamic oligopoly](markov-perfect-equilibrium-of-dynamic-oligopoly.md)
- [Threshold cutoff characterization of exit and entry policies](dynamic-investment-cutoff-and-exit-monotonicity.md)
- [Brouwer's fixed-point theorem for the standard simplex](../../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point.md)

## Expansion

Decomposing Doraszelski–Satterthwaite's symmetric MPE existence proof into self-contained lemmas requires:

- **Uniform value bounds:** proving that every feasible value vector lies in the compact hypercube $[\underline{V}, \bar{V}]^{|\Omega \times \mathcal{S}_{-1}|}$ determined by $\min \pi / (1 - \beta)$ and $\max \pi / (1 - \beta)$ (adjusted for scrap bounds).
- **Continuity of the symmetric best-response and Bellman operator:** proving that the joint best-response and Bellman map on symmetric $(\bar{V}, x, p^{\mathrm{stay}}, p^{\mathrm{ent}})$ is continuous (using unique investment maximizer, Berge's maximum theorem, and continuous scrap/entry CDFs) on a compact convex finite-dimensional product space.
- **Brouwer fixed point:** invoking Brouwer's fixed-point theorem to obtain a symmetric fixed point $(\bar{V}^*, x^*, p^{\mathrm{stay}*}, p^{\mathrm{ent}*})$.

## Sources

- Ulrich Doraszelski and Mark Satterthwaite, "Computable Markov-perfect industry dynamics", *The RAND Journal of Economics* 41(2):215–243, 2010, [doi:10.1111/j.1756-2171.2010.00097.x](https://doi.org/10.1111/j.1756-2171.2010.00097.x), Section 6, Proposition 5 (p. 237) and Theorem 1 (p. 240).
