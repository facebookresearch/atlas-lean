# Stochastic Lagrange multipliers for stochastic control with an almost-sure inequality constraint

This page is about stochastic optimal control of a jump diffusion under a pathwise upper bound, holding almost surely, on an integral of the state and control. It states that an almost surely non-negative random Lagrange multiplier whose penalised optimal control meets the bound with equality yields a solution of the constrained problem.

**Framework.** On a filtered probability space carrying a Brownian motion $B$ and an independent compensated Poisson random measure $\tilde N(dt,dz)$, with the filtration $\{\mathcal F_t\}_{t \in [0,T]}$ they generate, a state process $X$ in $\mathbb R^n$ is driven by a control process $u$ with values in a set $\mathcal U$:

$$dX(t) = b\big(t,X(t),u(t)\big)\,dt + \sigma\big(t,X(t),u(t)\big)\,dB(t) + \int_{\mathbb R}\gamma\big(t,X(t^-),u(t^-),z\big)\,\tilde N(dt,dz), \qquad X(0) = x.$$

For given continuous $f$ and $g$, a control $u$ is admissible, $u \in \mathcal A$, if this equation has a unique strong solution $X_u$ and the cost $J^u(x) = E^x\big[\int_0^T f(t,X_u(t),u(t))\,dt + g(X_u(T))\big]$ is finite. A continuous function $M$ defines the constraint, with $E^x\big[\int_0^T |M(t,X_u(t),u(t))|\,dt\big] < \infty$ for every $u \in \mathcal A$.

**Penalised problems.** Let $\Lambda$ be the set of $\mathcal F_T$-measurable integrable random variables $\mu$ (stochastic multipliers). For $\mu \in \Lambda$ and $u \in \mathcal A$ let

$$J^u_\mu(x) = E^x\Big[\int_0^T f(t,X_u(t),u(t))\,dt + g(X_u(T)) + \mu\int_0^T M(t,X_u(t),u(t))\,dt\Big],$$

defined when the expectation exists (it equals $J^u(x)$ when $\int_0^T M(t,X_u(t),u(t))\,dt = 0$ almost surely), and let $\phi_\mu(x)$ be its infimum over the $u \in \mathcal A$ for which it is defined.

**Theorem.** Suppose that for every $\mu \in \Lambda$ some $u^*_\mu \in \mathcal A$ attains $\phi_\mu(x)$, and that $\mu_0 \in \Lambda$ with $\mu_0 \ge 0$ almost surely satisfies $\int_0^T M(t,X_{u^*_{\mu_0}}(t),u^*_{\mu_0}(t))\,dt = 0$ almost surely. Then $u^*_{\mu_0}$ is optimal for the constrained problem

$$\phi(x) = \inf\Big\{J^u(x) : u \in \mathcal A,\ \int_0^T M(t,X_u(t),u(t))\,dt \le 0 \text{ almost surely}\Big\},$$

and $\phi(x) = \phi_{\mu_0}(x)$ (the source's Theorem 5.6, Type II with an inequality constraint).

## Depends on

- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Standard real Brownian motion](../../../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-standard-brownian-motion.md)
- [Poisson random measure with σ-finite intensity](../../../../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [Natural filtration of a family of functions](../../../../../../Probability/stochastic-processes/filtrations/filtration-natural.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above.

- The PrEP model's Type II budget constraint (3.4), $\int_0^T S(t)u(t)c(t)\,dt \le \mathcal V$ almost surely, with a cost $c(t)$ per treated individual, is a constraint of this kind.
- The source writes the framework in one dimension for notational simplicity and states that its results carry over to several dimensions, as its five-dimensional PrEP model needs.
- The source writes $E^x[\int_0^T M\,dt] < \infty$ (Section 5.2); the statement above asks for $E^x[\int_0^T |M|\,dt] < \infty$.
- The source writes $E[\mu] < \infty$ for the stochastic multipliers; the statement above asks for $E[|\mu|] < \infty$.

## Sources

- Jasmina Ɖorđević, Kristina Rognlien Dahl, "Stochastic optimal control of pre-exposure prophylaxis for HIV infection for a jump model", Journal of Mathematical Biology 89 (2024), 55, <https://doi.org/10.1007/s00285-024-02151-3>. Published version of arXiv:2009.03594, cited next; locators there refer to the arXiv version.
- Kristina Rognlien Dahl, Jasmina Djordjević, "Stochastic optimal control of pre-exposure prophylaxis for HIV infection", arXiv:2009.03594 (2020), Section 3 (budget constraint (3.4)), Section 5.2 (problems (5.4)–(5.5), Theorem 5.6) and Section 6.2, <https://doi.org/10.48550/arXiv.2009.03594>.
