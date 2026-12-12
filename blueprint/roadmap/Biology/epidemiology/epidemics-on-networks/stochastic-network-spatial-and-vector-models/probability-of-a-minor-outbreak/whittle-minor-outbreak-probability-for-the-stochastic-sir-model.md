# Whittle's minor-outbreak probability for the stochastic SIR model

**Model.** The independent-infective branching approximation of the closed-population stochastic SIR model, with infection rate $\beta > 0$, recovery rate $\gamma > 0$ and $R_0 = \beta/\gamma$.

**Branching approximation.** When $S \approx N$, each infective independently either infects (rate $\beta$) or recovers (rate $\gamma$), so the next event produces two infectives or none. The offspring probability generating function is

$$f(u) = \frac{\gamma}{\beta+\gamma} + \frac{\beta}{\beta+\gamma}\,u^2, \qquad u \in [0,1] \quad \text{(Eq. 5)},$$

with $f'(1) = 2\beta/(\beta + \gamma) > 1 \iff R_0 > 1$.

**Proposition.** The fixed points of $f$ are $u = 1$ and $u = 1/R_0$; for $R_0 \ge 1$ both lie in $[0,1]$ (they coincide at $R_0 = 1$), and for $R_0 < 1$ the only fixed point in $[0,1]$ is $u = 1$. The extinction probability of the branching process started from $I(0) = i$ infectives is

$$\mathbb{P}(\text{minor outbreak}) = \begin{cases} (1/R_0)^i, & R_0 > 1,\\ 1, & R_0 \le 1,\end{cases} \qquad \mathbb{P}(\text{major outbreak}) = 1 - \mathbb{P}(\text{minor outbreak}).$$

For $R_0 > 1$ the fixed point $1/R_0$ is a stable and $u = 1$ an unstable equilibrium, and for $R_0 < 1$ the fixed point $u = 1$ is a stable equilibrium, of Allen's extinction-probability equation $u' = g(u) = (\beta+\gamma)(f(u) - u)$ on $[0,1]$ (Appendix B, Eq. B.4). An equilibrium $q \in [0,1]$ with $g(q) = 0$ is stable when $(u - q)\,g(u) < 0$, and unstable when $(u - q)\,g(u) > 0$, for all $u \in [0,1]$ with $0 < |u - q| < \delta$, for some $\delta > 0$. Allen's Appendix B shows that $u = 1$ (for $R_0 < 1$) and $u = 1/R_0$ (for $R_0 > 1$) are the stable steady states of that equation, and does not state that $u = 1$ is unstable.

## Expansion

Solving $f(u) = u$ gives $\beta u^2 - (\beta + \gamma)u + \gamma = 0$, i.e. $(u - 1)(\beta u - \gamma) = 0$. The extinction probability of a Galton–Watson process is the smallest fixed point of its offspring generating function in $[0,1]$, which is $1/R_0$ when $R_0 > 1$ and $1$ otherwise. Separate lines of descent are independent in the branching approximation, so $i$ initial infectives all go extinct with probability $(1/R_0)^i$. The approximation is accurate for large $N$ and few initial infectives; with $\beta = 0.3$, $\gamma = 0.15$ and $I(0) = 2$ it predicts a minor outbreak in one of four runs.

Statement prerequisites:

- [Comparison principle for Galton–Watson extinction](../../../stochastic-epidemic-models/superspreading-and-negative-binomial-offspring/extinction-prob-le-of-pgf-le.md)

## Sources

- L. J. S. Allen, "A primer on stochastic epidemic models: Formulation, numerical simulation, and analysis", Infectious Disease Modelling 2(2) (2017) 128–142, Sections 3.3–3.4, Eqs. 5–6, <https://doi.org/10.1016/j.idm.2017.03.001> (PMC6002090).
- P. Whittle, "The outcome of a stochastic epidemic—a note on Bailey's paper", Biometrika 42 (1955) 116–122.
