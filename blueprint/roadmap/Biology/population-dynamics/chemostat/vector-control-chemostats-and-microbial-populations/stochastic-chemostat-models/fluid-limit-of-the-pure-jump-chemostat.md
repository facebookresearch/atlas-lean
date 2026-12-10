# Fluid limit of the pure jump chemostat

This page asks how the five-mechanism pure jump chemostat behaves when every scale parameter grows, so that jumps become small and frequent, and whether its paths then follow the deterministic chemostat ODE.

The deterministic chemostat with biomass $b$, substrate $s$, dilution rate $D>0$, feed concentration $s^{\rm in}$, yield coefficient $k>0$ and specific growth rate $\mu$ (non-negative, $\mu(0)=0$, $\mu(s)>0$ for $s>0$, $\mu\le\mu_{\max}<\infty$, continuous at $0$; e.g. Monod or Haldane) is

$$\dot b=[\mu(s)-D]\,b,\qquad \dot s=-k\,\mu(s)\,b+D\,(s^{\rm in}-s).$$

**Pure jump model.** Fix scale parameters $K=(K_1,\dots,K_5)$, $K_i>0$. The process $X_t=(B_t,S_t)$ on $\mathbb{R}_+^2$ jumps according to five mechanisms with rates $\lambda_i(x)$ and jumps $\nu_i(x)$, $x=(b,s)$, where $a\wedge c=\min(a,c)$:

| mechanism | rate $\lambda_i(x)$ | jump $\nu_i(x)$ |
|---|---|---|
| biomass growth | $K_1\mu(s)b$ | $(1/K_1,\,0)$ |
| substrate consumption | $K_2k\mu(s)b$ | $(0,\,-(1\wedge K_2s)/K_2)$ |
| substrate inflow | $K_3Ds^{\rm in}$ | $(0,\,1/K_3)$ |
| biomass outflow | $K_4Db$ | $(-(1\wedge K_4b)/K_4,\,0)$ |
| substrate outflow | $K_5Ds$ | $(0,\,-(1\wedge K_5s)/K_5)$ |

so each mechanism has the mean increment prescribed by the stochastic mass-action law, while $K_i$ sets its variance (small frequent jumps for large $K_i$).

Write $X^K_t$ for this process with scale parameters $K$, $x(t)=(b(t),s(t))$ for a solution of the deterministic chemostat, $\|\cdot\|$ for the Euclidean norm on $\mathbb{R}^2$ and $\mathbb{P}$ for probability.

**Theorem.** Assume in addition that $\mu$ is locally Lipschitz on $[0,\infty)$ (as Monod and Haldane kinetics are) and that $X^K_0\to x(0)$ in probability. If $x(t)$ solves the deterministic chemostat with the same initial condition, then for all $T>0$ and $\delta>0$,

$$\mathbb{P}\Big(\sup_{0\le t\le T}\|X^K_t-x(t)\|\ge\delta\Big)\to0\qquad\text{as } K_i\to\infty\ \text{for all } i .$$

## Expansion

The fluid limit is Kurtz's law of large numbers for density-dependent jump processes: the compensated martingales have quadratic variation $O(1/K_i)$, and Gronwall's inequality on the Lipschitz drift gives uniform convergence in probability.

## Depends on

- [Chemostat equilibria and the washout threshold](../../chemostat-equilibria-and-washout.md)
- [Pure jump chemostat: non-explosion and moments](pure-jump-chemostat-non-explosion-and-moments.md)

## Proof depends on

- [Gronwall inequality in integral form](../../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Pure jump chemostat: jump SDE representation](pure-jump-chemostat-jump-sde-representation.md)

## Sources

- F. Campillo, M. Joannides and I. Larramendy-Valverde, *Stochastic models of the chemostat*, arXiv:1011.5108 (2010), <https://doi.org/10.48550/arXiv.1011.5108>. Section "Models at different scales", asymptotic analysis (fluid limit of the pure jump model).
