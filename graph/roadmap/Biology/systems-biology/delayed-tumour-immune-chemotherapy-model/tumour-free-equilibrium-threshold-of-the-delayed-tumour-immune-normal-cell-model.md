# Tumour-free equilibrium threshold of the delayed tumour-immune-normal cell model

**Model.** Let $E(t)$ be activated effector immune cells, $T(t)$ tumour cells and $N(t)$ normal cells, with a recruitment delay $\tau\ge 0$ and no drug ($u\equiv 0$):

$$
\begin{aligned}
E'(t)&=\sigma+\frac{\rho E(t-\tau)T(t-\tau)}{\eta+T(t-\tau)}-\mu E(t-\tau)T(t-\tau)-\delta E(t),\\
T'(t)&=r_2T(t)\bigl(1-\beta T(t)\bigr)-nE(t)T(t)-c_1N(t)T(t),\\
N'(t)&=r_3N(t)\bigl(1-\beta_2N(t)\bigr)-c_2T(t)N(t),
\end{aligned}
$$

with all parameters positive, continuous nonnegative initial functions on $[-\tau,0]$, and normalization $\beta_2=1$.

Write $x=(E,T,N)$ and denote the right-hand side by $F(x(t),x(t-\tau))$. A forward solution is continuous on $[-\tau,\infty)$ and satisfies the equations with right derivatives for $t\ge0$. The characteristic roots at an equilibrium $q$ are the zeros, with multiplicity, of

$$
z\longmapsto\det\left(zI-D_1F(q,q)-e^{-z\tau}D_2F(q,q)\right),\qquad z\in\mathbb C,
$$

where $D_1$ and $D_2$ are the Jacobians in the current and delayed states respectively.

**Statement.** The tumour-free steady state is $E_0=(\sigma/\delta,\,0,\,1)$. Its linearization has eigenvalues

$$
\lambda_1=-\delta,\qquad \lambda_2=r_2-\frac{n\sigma}{\delta}-c_1,\qquad \lambda_3=-r_3,
$$

independently of $\tau$. The only possibly nonzero entry of $D_2F(E_0,E_0)$ is in row $E$, column $T$. For every fixed delay $\tau\ge0$, a sufficient condition for local asymptotic stability of $E_0$ is

$$
r_2<\frac{n\sigma}{\delta}+c_1.
$$

Here histories sufficiently close to the constant $E_0$ admit forward solutions, and every such solution converges to $E_0$. For each $\varepsilon>0$ there is also a history radius $a>0$ such that all solutions starting within $a$ stay within $\varepsilon$ of $E_0$ for all $t\ge0$ (Lyapunov stability). Distances use the maximum norm on states and its supremum over $[-\tau,0]$ on histories. No converse is asserted.

The lethal state $(\sigma/\delta,0,0)$ is an equilibrium with eigenvalues $-\delta$, $r_2-n\sigma/\delta$ and $r_3>0$. It is always an unstable saddle: Lyapunov stability fails and there are roots of both signs, even when the middle root is zero.

## Expansion

In the coordinate order $(E,N,T)$ the characteristic matrix at $E_0$ is upper triangular. The factor $e^{-z\tau}$ occurs only off the diagonal. The quantity $n\sigma/\delta$ is the per-capita kill exerted by the tumour-free immune equilibrium $\sigma/\delta$; the condition says immune kill plus competition from normal tissue must exceed intrinsic tumour growth. If the condition fails, this criterion no longer guarantees a stable tumour-free state, which motivates the optimal control formulation of the companion article. Coexisting equilibria $(f(T^*),T^*,1-(c_2/r_3)T^*)$ solve a cubic in $T^*$ and can number zero to three; for those, stability can be lost at a critical delay through a Hopf bifurcation.

## Sources

- Rihan FA, Abdelrahman DH, Al-Maskari F, Ibrahim F, Abdeen MA. Delay differential model for tumour-immune response with chemoimmunotherapy and optimal control. *Computational and Mathematical Methods in Medicine* (2014) 982978. <https://doi.org/10.1155/2014/982978>. PMCID: PMC4147205. Section 3.1, Eqs. (12)-(13); Section 3.2.
