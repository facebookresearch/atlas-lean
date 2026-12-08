# Lander–Nie–Wan model has a unique steady state

This page is about the stationary problem of the Lander–Nie–Wan model of morphogen transport with reversible receptor binding. It asks whether the reaction–diffusion system for free morphogen and bound receptors has a nonnegative equilibrium, and how that equilibrium is described.

**Model.** Let $\Omega \subset \mathbb{R}^n$ be a bounded domain with $C^{1,1}$ boundary split into two disjoint parts, $\partial\Omega = \Gamma_D \sqcup \Gamma_N$, and let $p > n \ge 1$. Free morphogen $l(t,x)$ diffuses in the tissue, binds receptors whose total (free plus bound) concentration is normalized to $1$, unbinds, and is degraded only in the bound state $s(t,x)$. After nondimensionalization the Lander–Nie–Wan model reads

$$
\begin{aligned}
\partial_t l - D\Delta l &= \delta s - l(1-s), && (t,x) \in (0,\infty)\times\Omega,\\
\partial_t s &= -(\delta+\epsilon)s + l(1-s), && (t,x) \in (0,\infty)\times\Omega,\\
-D\,\nabla_n l &= -\nu \ \text{ on } \Gamma_N, \qquad l = 0 \ \text{ on } \Gamma_D,
\end{aligned}
$$

with diffusion $D > 0$, unbinding rate $\delta > 0$, degradation rate $\epsilon > 0$ and a time-independent source flux $0 \le \nu \in W^{1-1/p}_p(\Gamma_N)$ entering through $\Gamma_N$. Here $\nabla_n$ is the derivative in the direction of the outer normal vector to $\Gamma_N$. $W^k_p(\Omega)$ is the Sobolev space of functions on $\Omega$ whose derivatives up to order $k$ lie in $L^p(\Omega)$, and $W^{1-1/p}_p(\Gamma_N)$ is the space of boundary traces on $\Gamma_N$ of functions in $W^1_p(\Omega)$. A nonnegative steady state is a pair of time-independent functions $l, s \ge 0$ that satisfies the system with $\partial_t l = \partial_t s = 0$.

**Theorem.** The system has a unique nonnegative steady state $(l_\infty, s_\infty)$, where $0 \le l_\infty \in W^2_p(\Omega)$ is the unique solution of the semilinear elliptic problem

$$
-D\Delta l_\infty = -\frac{\epsilon\, l_\infty}{\delta + \epsilon + l_\infty} \ \text{ in } \Omega, \qquad -D\nabla_n l_\infty = -\nu \ \text{ on } \Gamma_N, \qquad l_\infty = 0 \ \text{ on } \Gamma_D,
$$

and $s_\infty = l_\infty/(\epsilon + \delta + l_\infty)$.

## Expansion

At equilibrium the $s$-equation is algebraic, $s = l/(\delta+\epsilon+l)$, and substituting it into the $l$-equation leaves a scalar elliptic problem with the bounded Michaelis–Menten-type sink $f(l)\,l$, $f(x) = \epsilon/(\delta+\epsilon+x)$. Existence follows from Schauder's fixed point theorem applied to the map $u \mapsto w$ solving the linear problem $-D\Delta w + f(u)w = 0$ with the same boundary data: since $0 \le f \le \epsilon/(\delta+\epsilon)$, elliptic estimates give $\|w\|_{W^2_p} \le C\|\nu\|_{W^{1-1/p}_p(\Gamma_N)}$, so the map has bounded, precompact range in $L^p$, and testing with $w_-$ shows $w \ge 0$.

## Sources

- M. Małogrosz, *Well-posedness and asymptotic behavior of a multidimensional model of morphogen transport*, arXiv:1112.5833 (2011), Section 3, Theorem 1. <https://doi.org/10.48550/arXiv.1112.5833>
- A. D. Lander, Q. Nie and F. Y. M. Wan, *Do morphogen gradients arise by diffusion?*, Developmental Cell 2 (2002) 785–796 (origin of the model).
