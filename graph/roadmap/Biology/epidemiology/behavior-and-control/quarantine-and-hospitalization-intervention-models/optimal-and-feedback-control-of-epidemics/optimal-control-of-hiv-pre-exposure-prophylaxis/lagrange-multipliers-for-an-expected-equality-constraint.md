# Lagrange multipliers for stochastic control with an expected-value equality constraint

This page is about stochastic optimal control of a jump diffusion under a constraint on the expected value of an integral of the state and control. It states that a Lagrange multiplier whose penalised optimal control satisfies the constraint yields a solution of the constrained problem.

**Framework.** On a filtered probability space carrying a Brownian motion $B$ and an independent compensated Poisson random measure $\tilde N(dt,dz)$, with the filtration $\{\mathcal F_t\}_{t \in [0,T]}$ they generate, a state process $X$ in $\mathbb R^n$ is driven by a control process $u$ with values in a set $\mathcal U$:

$$dX(t) = b\big(t,X(t),u(t)\big)\,dt + \sigma\big(t,X(t),u(t)\big)\,dB(t) + \int_{\mathbb R}\gamma\big(t,X(t^-),u(t^-),z\big)\,\tilde N(dt,dz), \qquad X(0) = x.$$

For given continuous $f$ and $g$, a control $u$ is admissible, $u \in \mathcal A$, if this equation has a unique strong solution $X_u$ and the cost $J^u(x) = E^x\big[\int_0^T f(t,X_u(t),u(t))\,dt + g(X_u(T))\big]$ is finite. A continuous function $M$ defines the constraint, with $E^x\big[\int_0^T |M(t,X_u(t),u(t))|\,dt\big] < \infty$ for every $u \in \mathcal A$.

**Penalised problems.** For a Lagrange multiplier $\lambda \in \mathbb R$ let

$$\phi_\lambda(x) = \inf_{u \in \mathcal A} E^x\Big[\int_0^T f(t,X_u(t),u(t))\,dt + g(X_u(T)) + \lambda\int_0^T M(t,X_u(t),u(t))\,dt\Big].$$

**Theorem.** Suppose that for every $\lambda \in \mathbb R$ the infimum $\phi_\lambda(x)$ is attained by some $u^*_\lambda \in \mathcal A$, and that $\lambda_0 \in \mathbb R$ satisfies $E^x\big[\int_0^T M(t,X_{u^*_{\lambda_0}}(t),u^*_{\lambda_0}(t))\,dt\big] = 0$. Then $u^*_{\lambda_0}$ is optimal for the constrained problem

$$\phi(x) = \inf\Big\{J^u(x) : u \in \mathcal A,\ E^x\Big[\int_0^T M(t,X_u(t),u(t))\,dt\Big] = 0\Big\},$$

and $\phi(x) = \phi_{\lambda_0}(x)$ (the source's Theorem 5.2, Type I with an equality constraint).

## Depends on

- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Standard real Brownian motion](../../../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-standard-brownian-motion.md)
- [Poisson random measure with σ-finite intensity](../../../../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [Natural filtration of a family of functions](../../../../../../Probability/stochastic-processes/filtrations/filtration-natural.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- Øksendal, *Stochastic Differential Equations*, Theorem 11.3.1, to which the source refers for the proof; no page on main.

## Remarks

The source's claims beyond the statement above.

- The PrEP model's budget $\int_0^T S(t)u(t)c(t)\,dt$, with a cost $c(t)$ per treated individual, gives such a constraint: it is Type I when it holds in expectation.
- The penalised problem has no constraint, so it can be solved by the stochastic maximum principle.
- The source writes the framework in one dimension for notational simplicity and states that its results carry over to several dimensions, as its five-dimensional PrEP model needs.
- The source writes $E^x[\int_0^T M\,dt] < \infty$ (Section 5.2); the statement above asks for $E^x[\int_0^T |M|\,dt] < \infty$.

## Sources

- Jasmina Ɖorđević, Kristina Rognlien Dahl, "Stochastic optimal control of pre-exposure prophylaxis for HIV infection for a jump model", Journal of Mathematical Biology 89 (2024), 55, <https://doi.org/10.1007/s00285-024-02151-3>. Published version of arXiv:2009.03594, cited next; locators there refer to the arXiv version.
- Kristina Rognlien Dahl, Jasmina Djordjević, "Stochastic optimal control of pre-exposure prophylaxis for HIV infection", arXiv:2009.03594 (2020), Section 3 (budget constraints (3.3)–(3.4)), Section 5.1 (problem (5.1)–(5.3) and Theorem 5.2) and Section 6.1, <https://doi.org/10.48550/arXiv.2009.03594>.
