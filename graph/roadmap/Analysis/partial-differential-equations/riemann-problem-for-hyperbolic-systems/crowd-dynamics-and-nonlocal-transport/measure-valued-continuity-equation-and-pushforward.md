# Measure-valued continuity equation and pushforward along characteristic flows

A family of nonnegative Radon measures $\mu_t$ solves the continuity equation $\partial_t \mu_t + \nabla \cdot (v\, \mu_t) = 0$ weakly when $t \mapsto \int \varphi \, d\mu_t$ is absolutely continuous with derivative $\int v \cdot \nabla \varphi \, d\mu_t$; the pushforward of a measure by a map moves its mass along that map.

Let $d \ge 1$, $T > 0$ and let $v : [0, T] \times \mathbb{R}^d \to \mathbb{R}^d$ be a velocity field. Let $\{\mu_t\}_{t \in [0, T]}$ be nonnegative Radon measures on the Borel $\sigma$-algebra of $\mathbb{R}^d$, with $v(t, \cdot)$ integrable with respect to $\mu_t$ for a.e. $t \in [0, T]$. The family is a **weak solution of the continuity equation**

$$
\partial_t \mu_t + \nabla \cdot (\mu_t\, v) = 0
$$

if, for every $\varphi \in C_c^1(\mathbb{R}^d)$, the map $t \mapsto \int_{\mathbb{R}^d} \varphi \, d\mu_t$ is absolutely continuous on $[0, T]$ and, for a.e. $t \in [0, T]$,

$$
\frac{d}{dt} \int_{\mathbb{R}^d} \varphi(x)\, d\mu_t(x) = \int_{\mathbb{R}^d} v(t, x) \cdot \nabla \varphi(x)\, d\mu_t(x);
$$

in particular, $\int \varphi \, d\mu_{t_2} - \int \varphi \, d\mu_{t_1} = \int_{t_1}^{t_2} \int v(t, x) \cdot \nabla \varphi(x)\, d\mu_t(x)\, dt$ for all $0 \le t_1 \le t_2 \le T$ and $\varphi \in C_c^1(\mathbb{R}^d)$.

For a Borel map $\gamma : \mathbb{R}^d \to \mathbb{R}^d$ and a finite nonnegative Borel measure $\mu$, the **pushforward** $\gamma_\# \mu$ is the measure $\gamma_\# \mu(A) = \mu(\gamma^{-1}(A))$ for Borel sets $A$; it has the same mass as $\mu$. If $v : \mathbb{R}^d \to \mathbb{R}^d$ is a Lipschitz vector field with flow $\Phi_t^v$ ($t \ge 0$), the **pushforward curve** of $\mu_0$ along $v$ is $t \mapsto \mu_t = (\Phi_t^v)_\# \mu_0$.

## Depends on

- [Global existence and uniqueness for globally Lipschitz ODEs](../../../ordinary-differential-equations/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)

## Proof depends on

- [Global existence and uniqueness for globally Lipschitz ODEs](../../../ordinary-differential-equations/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)

## Sources

- [E. Cristiani, B. Piccoli, and A. Tosin, Multiscale modeling of granular flows with application to crowd dynamics, *Multiscale Model. Simul.* 9 (2011), 155–182](https://doi.org/10.1137/100797515), Section 2, eqs. (1)–(3) (arXiv:1006.0694v1).
- [B. Piccoli and F. Rossi, Generalized Wasserstein distance and its application to transport equations with source, *Arch. Ration. Mech. Anal.* 211 (2014), 335–358](https://doi.org/10.1007/s00205-013-0669-x), Section 1.1 (push-forward $\gamma \# \mu$) and Section 1.5 (the curve $\mu_t = \Phi_t^v \# \mu_0$ for a Lipschitz vector field $v$).
