# Isaacs and Hamilton–Jacobi–Bellman PDEs for rare-event importance sampling

Evaluating the exponential decay rate of the second moment of an importance sampling estimator leads to a zero-sum differential game whose Isaacs PDE pairs naturally with the Hamilton–Jacobi–Bellman PDE of the rare-event value function.

Let $b : \mathbb{R}^d \to \mathbb{R}^d$ and $\sigma : \mathbb{R}^d \to \mathbb{R}^{d \times m}$ be bounded and globally Lipschitz, let $g : \mathbb{R}^d \to [0, \infty)$ be bounded and continuous, and define the rare-event large-deviation value function

$$
U(t, x) := \inf_{u \in L^2([t, T], \mathbb{R}^m)} \left\{ \frac{1}{2} \int_t^T |u(s)|^2\, ds + g(\varphi(T)) : \dot{\varphi} = b(\varphi) + \sigma(\varphi) u,\; \varphi(t) = x \right\}.
$$

The associated **Hamilton–Jacobi–Bellman (HJB) equation** is

$$
\partial_t U + \mathbb{H}(x, \nabla_x U) = 0 \quad \text{on } [0, T) \times \mathbb{R}^d, \qquad U(T, x) = g(x),
$$

with Hamiltonian $\mathbb{H}(x, p) := \inf_{u \in \mathbb{R}^m} \bigl\{(b(x) + \sigma(x) u)\cdot p + \frac{1}{2}|u|^2\bigr\} = b(x)\cdot p - \frac{1}{2}|\sigma(x)^\top p|^2$.

For a feedback sampling control $v(t, x)$ yielding sampled drift $b + \sigma v$, applying the Boué–Dupuis representation to $-\varepsilon \log \bar{\mathbb{E}}^\varepsilon[(\hat{\theta}^\varepsilon)^2]$ (and setting $w := u + v$ for the net controlled drift $b + \sigma w$) gives a two-player zero-sum differential game in which the sampler maximizes over $v$ and nature minimizes over $w$, with **Isaacs equation**

$$
\partial_t W + \mathbb{G}(x, \nabla_x W) = 0 \quad \text{on } [0, T) \times \mathbb{R}^d, \qquad W(T, x) = 2 g(x),
$$

where

$$
\mathbb{G}(x, p) := \sup_{v \in \mathbb{R}^m} \inf_{w \in \mathbb{R}^m} \left\{ \bigl(b(x) + \sigma(x) w\bigr) \cdot p + \frac{1}{2}|w|^2 + w \cdot v - \frac{1}{2}|v|^2 \right\} = b(x)\cdot p - \frac{1}{4}|\sigma(x)^\top p|^2,
$$

attained at saddle point $w^* = -\sigma(x)^\top p - v$, $v^* = -\frac{1}{2}\sigma(x)^\top p$. In particular, $W = 2U$ solves the Isaacs equation whenever $U$ solves the HJB equation, with optimal feedback control $v^*(t, x) = -\frac{1}{2}\sigma(x)^\top \nabla_x W(t, x) = -\sigma(x)^\top \nabla_x U(t, x)$.

## Depends on

- [Importance sampling estimator and asymptotic optimality for rare events](importance-sampling-estimator-and-asymptotic-efficiency.md)
- [Boué–Dupuis variational representation for Brownian functionals](../freidlin-wentzell-small-noise-ldp/boue-dupuis-variational-representation.md)

## Proof depends on

- [Importance sampling estimator and asymptotic optimality for rare events](importance-sampling-estimator-and-asymptotic-efficiency.md)
- [Boué–Dupuis variational representation for Brownian functionals](../freidlin-wentzell-small-noise-ldp/boue-dupuis-variational-representation.md)

## Sources

- P. Dupuis and H. Wang, *Importance sampling, large deviations, and differential games*, Stoch. Stoch. Rep. 76 (2004), 481–508, Section 3, [Taylor & Francis](https://doi.org/10.1080/10451120410001733845).
- P. Dupuis and H. Wang, *Subsolutions of an Isaacs equation and efficient schemes for importance sampling*, Math. Oper. Res. 32 (2007), 723–757, Section 2, [INFORMS](https://doi.org/10.1287/moor.1070.0266).
