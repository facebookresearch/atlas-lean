# Pure jump chemostat drift equals chemostat field

This page compares the mean dynamics of the five-mechanism pure jump chemostat with the deterministic chemostat: it asks where in the state space the drift of the jump process coincides with the vector field of the classical ODE.

The deterministic chemostat with biomass $b$, substrate $s$, dilution rate $D>0$, feed concentration $s^{\rm in}$, yield coefficient $k>0$ and specific growth rate $\mu$ (non-negative, $\mu(0)=0$, $\mu(s)>0$ for $s>0$, $\mu\le\mu_{\max}<\infty$, continuous at $0$; e.g. Monod or Haldane) is

$$\dot b=[\mu(s)-D]\,b,\qquad \dot s=-k\,\mu(s)\,b+D\,(s^{\rm in}-s).$$

Its vector field, the chemostat vector field, is $f(b,s)=\big([\mu(s)-D]\,b,\;-k\,\mu(s)\,b+D\,(s^{\rm in}-s)\big)$.

**Pure jump model.** Fix scale parameters $K=(K_1,\dots,K_5)$, $K_i>0$. The process $X_t=(B_t,S_t)$ on $\mathbb{R}_+^2$ jumps according to five mechanisms with rates $\lambda_i(x)$ and jumps $\nu_i(x)$, $x=(b,s)$, where $a\wedge c=\min(a,c)$:

| mechanism | rate $\lambda_i(x)$ | jump $\nu_i(x)$ |
|---|---|---|
| biomass growth | $K_1\mu(s)b$ | $(1/K_1,\,0)$ |
| substrate consumption | $K_2k\mu(s)b$ | $(0,\,-(1\wedge K_2s)/K_2)$ |
| substrate inflow | $K_3Ds^{\rm in}$ | $(0,\,1/K_3)$ |
| biomass outflow | $K_4Db$ | $(-(1\wedge K_4b)/K_4,\,0)$ |
| substrate outflow | $K_5Ds$ | $(0,\,-(1\wedge K_5s)/K_5)$ |

so each mechanism has the mean increment prescribed by the stochastic mass-action law, while $K_i$ sets its variance (small frequent jumps for large $K_i$). The drift of the process at $x$ is $\sum_{i=1}^5\lambda_i(x)\nu_i(x)$.

**Lemma.** For the pure jump chemostat $X_t$: Away from the strip $\{b\le1/K_4\}\cup\{s\le1/K_2\}\cup\{s\le1/K_5\}$ its drift $\sum_i\lambda_i(x)\nu_i(x)$ equals the chemostat vector field, that is $\sum_i\lambda_i(x)\nu_i(x)=f(x)$ for every $x=(b,s)\in\mathbb{R}_+^2$ outside this strip.

## Expansion

The jumps are aggregated packets of individual events, so the process is mesoscopic: it keeps the geometry of the chemostat (positivity, the five physical fluxes) while letting the variance of each flux be tuned separately, e.g. bacterial mass is about $10^6$ times a substrate molecule's, so $K_1,K_4\ll K_2,K_3,K_5$ is typical.

## Depends on

- [Chemostat equilibria and the washout threshold](../../chemostat-equilibria-and-washout.md)

## Proof depends on

None.

## Sources

- F. Campillo, M. Joannides and I. Larramendy-Valverde, *Stochastic models of the chemostat*, arXiv:1011.5108 (2010), <https://doi.org/10.48550/arXiv.1011.5108>. Section "Models at different scales", pure jump model: representation of $X_t$ with drift equal to the chemostat ODE except through the terms $(1\wedge K_i s)$, $(1\wedge K_i b)$ near the axes.
