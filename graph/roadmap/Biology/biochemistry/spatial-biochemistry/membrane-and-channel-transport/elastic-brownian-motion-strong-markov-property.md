# Strong Markov property of elastic Brownian motion

Fix $\kappa>0$ and, for each $x\ge0$, the [elastic Brownian motion](elastic-brownian-motion-on-a-half-line.md) $(Z_t)_{t\geq0}$ with parameter $\kappa$ started at $x$ and cemetery point $\dagger$.

The process $Z$ is a strong Markov process on $[0,\infty)\cup\{\dagger\}$.

## Depends on

- [Elastic Brownian motion on a half-line](elastic-brownian-motion-on-a-half-line.md)
- [Filtrations and stopping times](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Natural filtration of a family of functions](../../../../Probability/stochastic-processes/filtrations/filtration-natural.md)
- [The σ-algebra at a stopping time](sigma-algebra-at-a-stopping-time.md)
- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Restriction of standard Brownian motion to nonnegative times](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/standard-brownian-law/is-brownian-real.md)
- [Strong Markov property of Brownian motion](../../../../Probability/stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md): the law and independence of the increments after a Brownian stopping time.
- [Joint continuity of Brownian local time](../../../../Probability/stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/trotter-jointly-continuous-brownian-local-time.md)
- [Occupation-times density formula](../../../../Probability/stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/occupation-times-density-formula.md): the symmetric occupation limit at a real level.
- [Memorylessness of the exponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md): multiplicative survival probabilities at nonnegative thresholds.

## Expansion

- A continuous, nondecreasing boundary local time $L$ of the reflected motion $R_t=|x+B_t|$, adapted to the natural filtration of the driving Brownian motion $B$, with the $1/(2\varepsilon)$ occupation normalization.
- For $u\ge0$, Borel dependence of the law of $(R_u,L_u)$ on the starting point. At each stopping time $S$ of $B$, the conditional law of $(R_{S+u},L_{S+u}-L_S)$ given the Brownian past on $\{S<\infty\}$ should be that law started at $R_S$.
- The strong Markov property under exponential killing on a continuous nondecreasing additive clock, for the raw natural filtration with survival at equality.
- The stopping-time identity for $Z$ in its raw natural filtration, with $Z_t=R_t$ when $L_t$ equals the independent exponential threshold $\xi$.
- A separate right-continuous version for piecing out, with its filtration and value at the lifetime specified.

## Sources

- A. Lejay, "The snapping out Brownian motion", *The Annals of Applied Probability* 26 (2016), 1727–1742, <https://doi.org/10.1214/15-AAP1131>. Edition used: the IMS electronic reprint of the published article, arXiv:1606.08230v1. Locator: Section 2, the assertion immediately following the definition of elastic Brownian motion, stated without proof (not read; unverified).
