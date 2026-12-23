# Existence and uniqueness of minimizers of uniformly convex integrals

Let $\Omega \subseteq \mathbb{R}^n$ be a bounded Lipschitz domain and let $g$ be a function on $\partial \Omega$ that is the trace of some function of the Sobolev space $H^1(\Omega)$, so that the class

$$\mathcal{A}_g = \{\, w \in H^1(\Omega) : w|_{\partial \Omega} = g \,\}$$

is not empty. Let $L \colon \mathbb{R}^n \to \mathbb{R}$ be smooth and uniformly convex: there are constants $0 < \lambda \le \Lambda$ with $\lambda |\xi|^2 \le \xi \cdot D^2 L(p)\, \xi \le \Lambda |\xi|^2$ for all $p, \xi \in \mathbb{R}^n$. Put

$$E(w) = \int_\Omega L(\nabla w)\, dx .$$

Then there is exactly one $u \in \mathcal{A}_g$ with $E(u) \le E(w)$ for all $w \in \mathcal{A}_g$. This minimizer is a weak solution of the Euler–Lagrange equation $\operatorname{div}\bigl(DL(\nabla u)\bigr) = 0$ in $\Omega$:

$$\int_\Omega DL(\nabla u) \cdot \nabla \varphi \, dx = 0 \qquad \text{for all } \varphi \in C^\infty_c(\Omega).$$

For $L(p) = \tfrac12 |p|^2$ the functional is the Dirichlet integral, the equation is the Laplace equation, and the statement is Dirichlet's principle for boundary values in the trace space.

**Proof.** By the upper bound on $D^2 L$ the function $L$ grows at most quadratically, so $E$ is finite on $\mathcal{A}_g$. A minimizing sequence $(w_k)$ in $\mathcal{A}_g$ is bounded in $H^1(\Omega)$: the lower bound on $D^2 L$ bounds the gradients $\nabla w_k$ in $L^2(\Omega)$, and the Poincaré inequality, applied to $w_k - w_0$ for a fixed $w_0 \in \mathcal{A}_g$, bounds the functions, since $w_k - w_0$ has trace zero. So a subsequence converges weakly in $H^1(\Omega)$, and its limit is in $\mathcal{A}_g$. The functional $E$ is lower semicontinuous for weak convergence, because $L$ is convex, so the limit is a minimizer. Two minimizers coincide because $L$ is strictly convex. The Euler–Lagrange equation follows by differentiating $E(u + \varepsilon \varphi)$ at $\varepsilon = 0$.

Uniform convexity gives both existence and uniqueness. If $L$ is not convex and takes its minimum at two points, minimizers need not be unique nor smooth, already for $n = 1$. Take $\Omega = (-1, 1)$, the boundary values $g(-1) = g(1) = 1$ and $L(p) = (p^2 - 1)^2$, which is not negative and vanishes exactly at $p = -1$ and $p = 1$. Then $E(w) \ge 0$ for every $w$, and $E(u) = 0$ for $u(x) = |x|$ and for $u(x) = 2 - |x|$, which have these boundary values and slope $\pm 1$ at every $x \ne 0$. So both are minimizers, and neither is differentiable at $0$.

## Depends on

- [Sobolev space $H^1(U)$](../mem-h1-on.md)

## Expansion

This page is still to be broken down. A good expansion has a definition page for the trace of a function of $H^1(\Omega)$ on the boundary of a bounded Lipschitz domain, statement pages for the weak compactness of bounded sets of $H^1(\Omega)$ and for the Poincaré inequality, a statement page for the lower semicontinuity of $E$ under weak convergence, and then the existence, the uniqueness and the weak Euler–Lagrange equation on pages of their own.

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 20, p. 470. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- X. Fernández-Real and X. Ros-Oton, *Regularity Theory for Elliptic PDE*, Zurich Lectures in Advanced Mathematics 28, EMS Press, 2022: Theorem 3.3 with Lemma 3.4 for the statement and the lower semicontinuity, the condition (3.1) of uniform convexity, Remark 3.1 for integrands that are not convex, and Theorem 1.10 for the case of the Dirichlet integral (numbering read in arXiv:2301.01564v1).
- D. Hilbert, *Über das Dirichletsche Prinzip*, Math. Ann. 59 (1904), 161–186.
