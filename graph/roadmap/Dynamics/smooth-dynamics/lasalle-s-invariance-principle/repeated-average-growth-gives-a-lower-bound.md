# Repeated average growth gives an eventual lower bound

Let $(\varphi_t)_{t\ge0}$ be a continuous semiflow on a topological space $X$, and let $P:X\to[0,\infty)$ and $\Psi:X\to\mathbb R$ be continuous with

$$
P(\varphi_t(x))=P(x)\,\exp\int_0^t\Psi(\varphi_s(x))\,ds\qquad(x\in X,\ t\ge0).
$$

Let $\rho,\gamma,T_*>0$ and $M\ge0$ be numbers such that $|\Psi|\le M$ on $X$ and such that for every $x\in X$ with $0<P(x)\le\rho$ there is a $T\in(0,T_*]$ with $\int_0^T\Psi(\varphi_s(x))\,ds\ge\gamma$. Then for every $x\in X$ with $P(x)>0$

$$
P(\varphi_t(x))\ge\rho\,e^{-MT_*}\qquad\text{for all }t\ge T_*\Bigl(1+\frac1\gamma\max\Bigl(0,\log\frac{\rho}{P(x)}\Bigr)\Bigr).
$$

The lower bound does not depend on $x$; the time after which it holds depends on $x$ only through $P(x)$. The space $X$ does not have to be compact or metrizable.

## Depends on

- [A jointly continuous time action](../../topological-symbolic-dynamics/actions-orbits-and-limit-sets/flows-on-topological-spaces/a-jointly-continuous-time-action.md), for semiflows, with the times $t\ge0$

## Proof depends on

- [A continuous function on a compact set attains its maximum](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md), for the last time in a compact interval at which $P$ is at least $\rho$ along the orbit

The integral lower bound from $\Psi\ge-M$ is the monotonicity of the interval integral, Mathlib's `intervalIntegral.integral_mono_on`.

## Expansion

Compare the statement with the corresponding step in the proof of the cited theorem of Hutson. The proof has two steps: $P$ exceeds $\rho$ after finitely many stretches of growth, and after that it cannot stay below $\rho$ for a time $T_*$.

## Related topics

- [Average Lyapunov functions for semiflows on compact spaces](average-lyapunov-functions-for-semiflows.md), the case of a compact space

## Sources

- V. Hutson, *A theorem on average Liapunov functions*, Monatshefte für Mathematik 98(4) (1984), 267–275, Theorem 2.2, <https://doi.org/10.1007/bf01540776> (not read; unverified): background, for functions that increase on average.
- The statement in this form, with the explicit time and lower bound, and its proof are derived here.
