# Tian–Du abstract Galerkin theorem for asymptotic compatibility

For conforming Galerkin discretizations of a family of parameterized coercive variational problems, uniform coercivity and continuity, asymptotic density of the discrete spaces in the local limit space, and Mosco-type compatibility of the bilinear forms guarantee unconditional asymptotic compatibility.

Let $H$ be a Hilbert space (such as $L^2(\Omega)$), let $\{(V_\delta, \|\cdot\|_{V_\delta})\}_{\delta \in [0, \delta_0]}$ be a family of Hilbert spaces continuously embedded in $H$ with $V_0 \subseteq V_\delta$ for $\delta > 0$, and let $a_\delta : V_\delta \times V_\delta \to \mathbb{R}$ be symmetric bilinear forms with right-hand side $f \in H$. Let $u_0 \in V_0$ be the unique solution of the limit variational problem $a_0(u_0, v) = (f, v)_H$ for all $v \in V_0$. For each $\delta \in (0, \delta_0]$ and $h > 0$, let $V_{\delta, h} \subset V_\delta$ be a closed finite-dimensional subspace, and let $u_{\delta, h} \in V_{\delta, h}$ solve $a_\delta(u_{\delta, h}, v_h) = (f, v_h)_H$ for all $v_h \in V_{\delta, h}$.

**(1) Uniform stability and continuity.** Suppose there exist constants $c_0, C_0 > 0$ independent of $\delta \in [0, \delta_0]$ such that $a_\delta(v, v) \ge c_0 \|v\|_H^2$ for all $v \in V_\delta$, $|a_\delta(u, v)| \le C_0 \|u\|_{V_\delta}\|v\|_{V_\delta}$, and $\|v\|_{V_\delta} \le C_0 \|v\|_{V_0}$ for all $v \in V_0$.

**(2) Precompactness and weak-to-strong form compatibility.** Suppose that whenever $\delta_n \to 0^+$ and $\sup_n a_{\delta_n}(v_n, v_n) < \infty$ with $v_n \in V_{\delta_n}$, the sequence $\{v_n\}$ is precompact in $H$, every cluster point $v$ belongs to $V_0$, and along any subsequence $v_n \to v$ in $H$ one has $\lim_{n\to\infty} a_{\delta_n}(v_n, w) = a_0(v, w)$ for every $w \in V_0$ together with $\liminf_{n\to\infty} a_{\delta_n}(v_n, v_n) \ge a_0(v, v)$.

**(3) Asymptotic density in the local space.** Suppose there exists a dense subspace $W \subset V_0$ such that for every $w \in W$ and every sequence $(\delta_n, h_n) \to (0, 0)$, there exists $w_n \in V_{\delta_n, h_n}$ with $\|w_n - w\|_{V_{\delta_n}} \to 0$.

Under assumptions (1)–(3), the Galerkin family $\{u_{\delta, h}\}$ is asymptotically compatible: for every sequence $(\delta_n, h_n) \to (0, 0)$,

$$
\lim_{n \to \infty} \|u_{\delta_n, h_n} - u_0\|_H = 0, \qquad \lim_{n \to \infty} a_{\delta_n}(u_{\delta_n, h_n}, u_{\delta_n, h_n}) = a_0(u_0, u_0).
$$

## Depends on

- [Asymptotic compatibility of nonlocal discretizations](asymptotic-compatibility-of-nonlocal-schemes.md)
- [Céa's lemma](../../finite-element-methods/c-a-s-lemma/norm-sub-galerkin-solution-le.md)

## Proof depends on

- [Asymptotic compatibility of nonlocal discretizations](asymptotic-compatibility-of-nonlocal-schemes.md)
- [Céa's lemma](../../finite-element-methods/c-a-s-lemma/norm-sub-galerkin-solution-le.md)
- [Existence of a Galerkin solution](../../finite-element-methods/c-a-s-lemma/exists-galerkin-solution.md)
- [Local limit of nonlocal volume-constrained diffusion](../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/nonlocal-vector-calculus-and-peridynamics/bbm-local-limit-of-nonlocal-diffusion-solutions.md)

## Sources

- [X. Tian and Q. Du, *Asymptotically Compatible Schemes and Applications to Robust Discretization of Nonlocal Models*, SIAM J. Numer. Anal. 52(4) (2014), 1641–1665](https://doi.org/10.1137/130942644), Section 3, Theorem 3.1.
- [X. Tian and Q. Du, *Asymptotically Compatible Schemes for Robust Discretization of Parametrized Problems with Applications to Nonlocal Models*, SIAM Review 62(1) (2020), 199–227](https://doi.org/10.1137/19m1296720), Section 2.3.
