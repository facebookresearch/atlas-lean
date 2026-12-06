# Incumbent and entrant Bellman equations in dynamic oligopoly

Given rivals' Markov strategies in an Ericson–Pakes industry, each incumbent's value function solves a discounted Bellman equation trading off scrap value against continuation investment, while the potential entrant compares expected post-entry value against its setup cost.

In an [Ericson–Pakes dynamic industry game](ericson-pakes-dynamic-industry-game.md), fix a profile $\sigma_{-i}$ of rivals' Markov investment, exit, and entry strategies inducing transition distribution $Q_{-i}(s'_{-i} \mid \omega_i, s_{-i})$ over rivals' next-period state $s'_{-i} \in \mathcal{S}_{-1}$ (where $s = e_{\omega_i} + s_{-i}$).

- The **incumbent Bellman value function** $V(\omega, s_{-i}; \phi)$ after observing scrap draw $\phi$ satisfies

    $$
    V(\omega, s_{-i}; \phi) = \pi(\omega, s) + \max\left\{ \phi,\; \sup_{x \in [0, \bar{x}]} \Bigl( -c(x) + \beta \mathbb{E}\bigl[\bar{V}(\omega', s'_{-i}) \mid \omega, s_{-i}, x, \sigma_{-i}\bigr] \Bigr) \right\},
    $$

    where $\bar{V}(\omega, s_{-i}) = \mathbb{E}_\phi[V(\omega, s_{-i}; \phi)]$ is the ex-ante (pre-shock) incumbent value function.

- A **potential entrant** observing setup-cost draw $\kappa$ enters if and only if its expected discounted post-entry value weakly exceeds $\kappa$:

    $$
    \beta \mathbb{E}\bigl[\bar{V}(\omega^e, s'_{-e}) \mid s, \sigma_{-e}\bigr] \ge \kappa.
    $$

## Depends on

- [Ericson–Pakes dynamic oligopoly industry game](ericson-pakes-dynamic-industry-game.md)

## Proof depends on

None.

## Sources

- Ulrich Doraszelski and Mark Satterthwaite, "Computable Markov-perfect industry dynamics", *The RAND Journal of Economics* 41(2):215–243, 2010, [doi:10.1111/j.1756-2171.2010.00097.x](https://doi.org/10.1111/j.1756-2171.2010.00097.x), Section 2 (Equations (1)–(4), pp. 219–221).
- Richard Ericson and Ariel Pakes, "Markov-Perfect Industry Dynamics: A Framework for Empirical Work", *The Review of Economic Studies* 62(1):53–82, 1995, [doi:10.2307/2297841](https://doi.org/10.2307/2297841), Sections II.C–II.D (Equations (4)–(8), pp. 59–62).
