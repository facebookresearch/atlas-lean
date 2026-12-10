# Multiple alternating equilibria and bistability

This page concerns the positive equilibria of a one-species chemostat with density-dependent growth and removal. It treats the case where the substrate level at which growth balances removal at infinite density lies below the level at which they balance at zero density, and asks how many positive equilibria exist, how stable they are, and whether washout and a positive state can both be stable.

**Model.** One species of total biomass $x \ge 0$ grows on a substrate of concentration $S \ge 0$ in a chemostat with dilution rate $D$ and input substrate $S_{in}$, according to the reduced chemostat

$$\dot S = D(S_{in} - S) - \mu(S,x)x, \qquad \dot x = (\mu(S,x) - d(x))x,$$

where $\mu(S,x)$ is a density-dependent per-capita growth function and $d(x)$ is a density-dependent removal rate. Assume $\mu(0,x) = 0$, $\mu > 0$ for $S > 0$, $\partial_S\mu > 0 > \partial_x\mu$, and $d(0) = D_0 > d(+\infty) = D_1$, $d' < 0$, $(xd)' > 0$ (with $D_0 \le D$). Here $\partial_S\mu$ and $\partial_x\mu$ are the partial derivatives of $\mu$, $d'$ is the derivative of $d$, and $(xd)'$ is the derivative of $x\,d(x)$. Let $f(S) = \mu(S,0)$, $g(S) = \mu(S,+\infty)$, $\lambda_0 = f^{-1}(D_0)$, $\lambda_1 = g^{-1}(D_1)$ (or $+\infty$ when the equation has no solution), and assume H4: if $\lambda_1 < \lambda_0$, then $d'(x) < \partial_x\mu(S,x)$ for all $S \in (\lambda_1,\lambda_0]$ and $x \ge 0$. An equilibrium $(S,x)$ is positive when $x > 0$, and the washout equilibrium is $E_0 = (S_{in},0)$.

**Proposition.** Under these assumptions, the following holds. If $\lambda_1 < \lambda_0 < S_{in}$, there is at least one positive equilibrium, and generically an odd number of them, alternately stable nodes and saddles; if $\lambda_1 < S_{in} < \lambda_0$, there are generically none or an even number, again alternating. In the latter case, when positive equilibria exist, the stable washout can coexist with a stable positive equilibrium: **bistability with monotone growth functions**, which the classical chemostat only shows for non-monotone growth.

## Expansion

Positive equilibria solve $\mu(S,x) = d(x)$ together with $D(S_{in} - S) = d(x)x$, and when flocs grow worse but are washed out less ($\lambda_1 < \lambda_0$) the curve can cross several times, producing alternating stability.

## Sources

- Radhouene Fekih-Salem, Jérôme Harmand, C. Lobry, Alain Rapaport and Tewfik Sari, "Extensions of the chemostat model with flocculation", arXiv:1106.6038 (2011), Section 4.1, Proposition 4.3, and Section 4.2, Proposition 4.5(2), <https://doi.org/10.48550/arXiv.1106.6038>.
