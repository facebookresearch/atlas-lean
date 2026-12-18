# Strang's second lemma for nonconforming finite element methods

When a discrete finite-element space is not a subspace of the continuous Sobolev space, Strang's second lemma bounds the error by the sum of the best-approximation error and a dual consistency residual measuring failure of Galerkin orthogonality.

Let $V$ be a real inner product space, let $V_h$ and $H$ be real normed spaces (neither completeness nor finite dimension is required), let $J_V : V \to H$ be a linear map (not required to be injective), and let $J_h : V_h \to H$ be a linear isometry. Let $a_h : H \times H \to \mathbb{R}$ be a continuous bilinear form bounded on $H$ with constant $M > 0$ ($|a_h(v, w)| \le M \|v\|_H \|w\|_H$) and uniformly coercive on $J_h(V_h)$ with constant $\alpha > 0$ ($a_h(J_h v_h, J_h v_h) \ge \alpha \|J_h v_h\|_H^2$ for all $v_h \in V_h$), let $F_h : V_h \to \mathbb{R}$ be continuous linear, and let $u_h \in V_h$ satisfy the discrete equation $a_h(J_h u_h, J_h v_h) = F_h(v_h)$ for all $v_h \in V_h$. Then for every $u \in V$,

$$
\|J_V u - J_h u_h\|_H \le \Bigl( 1 + \frac{M}{\alpha} \Bigr) \inf_{v_h \in V_h} \|J_V u - J_h v_h\|_H + \frac{1}{\alpha} \sup_{w_h \in V_h \setminus \{0\}} \frac{|a_h(J_V u, J_h w_h) - F_h(w_h)|}{\|J_h w_h\|_H}.
$$

When $V_h = \{0\}$, the residual supremum is taken to be zero.

The first term measures approximation quality of $V_h$, while the second term measures the nonconforming consistency error (for example, inter-element jump residuals in the Crouzeix–Raviart element or discontinuous Galerkin methods). Unlike Strang's first lemma, which treats variational crimes inside $V_h \subset V$, the second lemma applies whenever $V_h \not\subset V$.

## Sources

- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 10, Section 10.1, (10.1.1) Lemma, p. 272, which states the estimate for subspaces $V$ and $V_h$ of a Hilbert space $H$; the statement above is its generalisation to a normed space $V(h)$.
- [P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM Classics, 2002](https://doi.org/10.1137/1.9780898719208), Chapter 4, Theorem 4.2.2, p. 210.
