# Whittle's minor-outbreak probability for the stochastic SIR model

**Model.** The independent-infective branching approximation of the closed-population stochastic SIR model, with infection rate $\beta > 0$, recovery rate $\gamma > 0$ and $R_0 = \beta/\gamma$. Its offspring law $\nu$ puts mass $\gamma/(\beta+\gamma)$ on $0$ and $\beta/(\beta+\gamma)$ on $2$, and

$$f(u) = \frac{\gamma}{\beta+\gamma} + \frac{\beta}{\beta+\gamma}\,u^2, \qquad u \in \mathbb{R} \quad \text{(Eq. 5)}.$$

**Proposition.** $\nu$ is a probability law whose generating function on $[0,1]$ is $f$. The derivative of $f$ at $1$ is $f'(1) = 2\beta/(\beta+\gamma)$, and $f'(1) > 1$ if and only if $R_0 > 1$. The real fixed points of $f$ are $u = 1$ and $u = 1/R_0$; for $R_0 \ge 1$ both lie in $[0,1]$ (they coincide at $R_0 = 1$), and for $R_0 < 1$ the only fixed point in $[0,1]$ is $u = 1$. For every $i \in \mathbb{N}$, the minor-outbreak probability from $i$ initial infectives, the supremum over generations $n$ of the probability that $i$ independent Galton–Watson processes with offspring law $\nu$ all have size $0$ at generation $n$, is $q^i$ for the extinction probability $q$ of one such process, and

$$\mathbb{P}(\text{minor outbreak}) = \begin{cases} (1/R_0)^i, & R_0 > 1,\\ 1, & R_0 \le 1,\end{cases} \qquad \mathbb{P}(\text{major outbreak}) = 1 - \mathbb{P}(\text{minor outbreak}),$$

where the major-outbreak probability is the infimum over $n$ of one minus that probability.

For Allen's extinction-probability equation $u' = g(u) = (\beta+\gamma)(f(u) - u)$ (Appendix B, Eq. B.4), an equilibrium $q \in [0,1]$ with $g(q) = 0$ is stable when, for some $\delta > 0$, $(u - q)\,g(u) < 0$ for all $u \in [0,1]$ with $0 < |u - q| < \delta$, and unstable when, for some $\delta > 0$, $(u - q)\,g(u) > 0$ for all such $u$. For $R_0 > 1$ the fixed point $1/R_0$ is a stable and $u = 1$ an unstable equilibrium, and for $R_0 < 1$ the fixed point $u = 1$ is a stable equilibrium.

## Expansion

Statement prerequisites:

- [Comparison principle for Galton–Watson extinction](../../../stochastic-epidemic-models/superspreading-and-negative-binomial-offspring/extinction-prob-le-of-pgf-le.md)

## Sources

- L. J. S. Allen, "A primer on stochastic epidemic models: Formulation, numerical simulation, and analysis", Infectious Disease Modelling 2(2) (2017) 128–142, Section 3.3, Eq. 5, and Appendix B, Eq. B.4, <https://doi.org/10.1016/j.idm.2017.03.001> (PMC6002090).
- P. Whittle, "The outcome of a stochastic epidemic—a note on Bailey's paper", Biometrika 42 (1955) 116–122.
