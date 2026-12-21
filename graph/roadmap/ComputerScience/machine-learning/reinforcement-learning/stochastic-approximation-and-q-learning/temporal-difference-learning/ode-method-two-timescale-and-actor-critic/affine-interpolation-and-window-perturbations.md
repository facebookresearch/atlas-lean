# Affine interpolation and vanishing perturbations on bounded time intervals

Let $F:\mathbb R^m\to\mathbb R^m$ be continuous and let $\gamma_i\ge 0$ for
$i\ge 1$, with $\gamma_i\to0$ and $\sum_{i\ge1}\gamma_i=\infty$.
For $x_0\in\mathbb R^m$ and perturbations $U_i\in\mathbb R^m$, deterministic or random, set

$$
x_{n+1}=x_n+\gamma_{n+1}(F(x_n)+U_{n+1}),\qquad
\tau_n=\sum_{i=1}^n\gamma_i\quad(n\ge0).
$$

For $0\le s<\gamma_{n+1}$ define the affine interpolation $X$ and the
piecewise constant perturbation $\bar U$ by

$$
X(\tau_n+s)=x_n+\frac{s}{\gamma_{n+1}}(x_{n+1}-x_n),\qquad
\bar U(\tau_n+s)=U_{n+1}.
$$

A zero step has an empty time interval. The **vanishing perturbation condition**
is that for every $T>0$,

$$
\Delta(t,T)=\sup_{0\le h\le T}\left\|\int_t^{t+h}\bar U(s)\,ds\right\|
\longrightarrow0\qquad(t\to\infty).
$$

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)
- [Oriented interval integral](../../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) with Lebesgue measure for the integral of $\bar U$ in $\Delta(t,T)$.

## Proof depends on

None.

## Sources

- Michel Benaïm, [*Dynamics of stochastic approximation algorithms*](https://www.numdam.org/item/SPS_1999__33__1_0.pdf), Séminaire de Probabilités (Strasbourg) 33 (1999), §4.1, pp. 11-12, (7), the interpolations around (8) and condition A1 in (10).
