# Stability of the unique positive equilibrium

This page concerns the unique positive equilibrium of a one-species chemostat with density-dependent growth and removal. It treats the case where growth balances removal at a lower substrate level at zero density than at infinite density, and asks whether this equilibrium is locally stable.

**Model.** One species of total biomass $x \ge 0$ grows on a substrate of concentration $S \ge 0$ in a chemostat with dilution rate $D$ and input substrate $S_{in}$, according to the reduced chemostat

$$\dot S = D(S_{in} - S) - \mu(S,x)x, \qquad \dot x = (\mu(S,x) - d(x))x,$$

where $\mu(S,x)$ is a density-dependent per-capita growth function and $d(x)$ is a density-dependent removal rate. Assume $\mu(0,x) = 0$, $\mu > 0$ for $S > 0$, $\partial_S\mu > 0 > \partial_x\mu$, and $d(0) = D_0 > d(+\infty) = D_1$, $d' < 0$, $(xd)' > 0$ (with $D_0 \le D$). Here $\partial_S\mu$ and $\partial_x\mu$ are the partial derivatives of $\mu$, $d'$ is the derivative of $d$, and $(xd)'$ is the derivative of $x\,d(x)$. Let $f(S) = \mu(S,0)$, $g(S) = \mu(S,+\infty)$, $\lambda_0 = f^{-1}(D_0)$, $\lambda_1 = g^{-1}(D_1)$ (or $+\infty$ when the equation has no solution), and assume H3: if $\lambda_0 < \lambda_1$, then $d'(x) > \partial_x\mu(S,x)$ for all $S \in [\lambda_0,\lambda_1)$ and $x \ge 0$. An equilibrium $(S,x)$ is positive when $x > 0$. The statement below assumes all these hypotheses. The existence and uniqueness of the positive equilibrium when $\lambda_0 < \min(\lambda_1, S_{in})$ is the result of [Unique positive equilibrium in the reduced model](unique-positive-equilibrium-in-the-reduced-model.md). This page adds its local asymptotic stability.

**Proposition.** If $\lambda_0 < \min(\lambda_1, S_{in})$, there is a unique positive equilibrium, and it is locally asymptotically stable.

## Sources

- Radhouene Fekih-Salem, Jérôme Harmand, C. Lobry, Alain Rapaport and Tewfik Sari, "Extensions of the chemostat model with flocculation", arXiv:1106.6038 (2011), Section 4.2, Proposition 4.5(1), <https://doi.org/10.48550/arXiv.1106.6038>.
