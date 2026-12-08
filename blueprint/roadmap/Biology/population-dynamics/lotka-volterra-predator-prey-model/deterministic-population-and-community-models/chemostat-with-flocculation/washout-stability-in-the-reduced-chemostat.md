# Washout stability in the reduced chemostat

This page concerns the washout equilibrium, where the species is absent, of a one-species chemostat in which both the growth function and the removal rate depend on the biomass density. It asks when washout is a saddle and when it is a stable node.

**Model.** One species of total biomass $x \ge 0$ grows on a substrate of concentration $S \ge 0$ in a chemostat with dilution rate $D$ and input substrate $S_{in}$, according to the reduced chemostat

$$\dot S = D(S_{in} - S) - \mu(S,x)x, \qquad \dot x = (\mu(S,x) - d(x))x,$$

where $\mu(S,x)$ is a density-dependent per-capita growth function and $d(x)$ is a density-dependent removal rate. Assume $\mu(0,x) = 0$, $\mu > 0$ for $S > 0$, $\partial_S\mu > 0 > \partial_x\mu$, and $d(0) = D_0 > d(+\infty) = D_1$, $d' < 0$, $(xd)' > 0$ (with $D_0 \le D$). Here $\partial_S\mu$ and $\partial_x\mu$ are the partial derivatives of $\mu$, $d'$ is the derivative of $d$, and $(xd)'$ is the derivative of $x\,d(x)$. Let $f(S) = \mu(S,0)$ and $\lambda_0 = f^{-1}(D_0)$ (or $+\infty$ when $f(S) = D_0$ has no solution).

**Proposition.** Under these assumptions, the washout equilibrium $E_0 = (S_{in},0)$ is a saddle if $\lambda_0 < S_{in}$ and a stable node if $\lambda_0 > S_{in}$.

## Sources

- Radhouene Fekih-Salem, Jérôme Harmand, C. Lobry, Alain Rapaport and Tewfik Sari, "Extensions of the chemostat model with flocculation", arXiv:1106.6038 (2011), Section 4.2, Proposition 4.4, <https://doi.org/10.48550/arXiv.1106.6038>.
