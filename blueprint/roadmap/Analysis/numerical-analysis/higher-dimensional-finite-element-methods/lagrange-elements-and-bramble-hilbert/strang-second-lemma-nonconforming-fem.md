# Strang's second lemma for nonconforming finite element methods

When a discrete finite-element space is not a subspace of the continuous Sobolev space, Strang's second lemma bounds the error by the sum of the best-approximation error and a dual consistency residual measuring failure of Galerkin orthogonality.

Let $V$ be a real Hilbert space, let $V_h$ be a finite-dimensional space not necessarily contained in $V$, and let $V(h) = V + V_h$ be equipped with a mesh-dependent norm $\|\cdot\|_h$. Let $a_h : V(h) \times V(h) \to \mathbb{R}$ be a bilinear form that is bounded on $V(h)$ with constant $M > 0$ ($|a_h(v, w)| \le M \|v\|_h \|w\|_h$) and uniformly coercive on $V_h$ with constant $\alpha > 0$ ($a_h(v_h, v_h) \ge \alpha \|v_h\|_h^2$ for all $v_h \in V_h$). Let $u \in V$ be the exact solution and let $u_h \in V_h$ solve $a_h(u_h, v_h) = F_h(v_h)$ for all $v_h \in V_h$. Then

$$
\|u - u_h\|_h \le \Bigl( 1 + \frac{M}{\alpha} \Bigr) \inf_{v_h \in V_h} \|u - v_h\|_h + \frac{1}{\alpha} \sup_{w_h \in V_h \setminus \{0\}} \frac{|a_h(u, w_h) - F_h(w_h)|}{\|w_h\|_h}.
$$

The first term measures approximation quality of $V_h$, while the second term measures the nonconforming consistency error (for example, inter-element jump residuals in the Crouzeix–Raviart element or discontinuous Galerkin methods). Unlike Strang's first lemma, which treats variational crimes inside $V_h \subset V$, the second lemma applies whenever $V_h \not\subset V$.

## Expansion

Statement prerequisites:

- [Strang's first lemma](../../strang-s-lemma/strang-first-lemma.md)
- [Céa's lemma, infimum form](../../c-a-s-lemma/norm-sub-galerkin-solution-le-i-inf.md)

Proof prerequisites:

- [Strang's first lemma](../../strang-s-lemma/strang-first-lemma.md)
- [Céa's lemma, infimum form](../../c-a-s-lemma/norm-sub-galerkin-solution-le-i-inf.md)

## Sources

- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 10, Section 10.1, Lemma 10.1.7, pp. 272–273.
- [P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM Classics, 2002](https://doi.org/10.1137/1.9780898719208), Chapter 4, Theorem 4.2.2, p. 210.
