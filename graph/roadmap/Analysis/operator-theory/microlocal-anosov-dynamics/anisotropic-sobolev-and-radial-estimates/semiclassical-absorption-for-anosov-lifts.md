# Semiclassical absorption for Anosov lifts

Let $X$ generate a smooth Anosov flow $\varphi_t$ on a nonempty closed smooth manifold $M$ with a smooth positive density and a Riemannian metric. Let $\mathcal E$ be a smooth Hermitian vector bundle of finite positive rank over $M$. A lift $\mathbf X$ is a linear operator on smooth sections satisfying $\mathbf X(fu)=(Xf)u+f\mathbf X u$ for every smooth scalar $f$ and smooth section $u$. Put $P_h=-ih\mathbf X$ for $0<h\le 1$, and $p(x,\xi)=\xi(X(x))$.

For $k\in\mathbb R$, use the semiclassical pseudodifferential classes $\Psi_h^k(M;\operatorname{End}\mathcal E)$, given in local frames by matrices of operators with symbols in $S_h^k$. The principal symbol $\sigma_h$ is taken modulo $hS_h^{k-1}$; *principally scalar* means that this class has a scalar multiple of the identity as representative. For an operator $A$ of order $k$ use the following subsets of the fiber-radial compactification $\overline{T^*M}$:

- $\mathrm{WF}_h(A)$ is the union of the essential supports of the full symbol entries: off this set they are $O(h^\infty\langle\xi\rangle^{-\infty})$ locally, where $\langle\xi\rangle=(1+|\xi|^2)^{1/2}$.
- $\operatorname{ell}_h(A)$ consists of points with a neighborhood on which the principal symbol has inverse of norm at most $C\langle\xi\rangle^{-k}$ for all sufficiently small $h$.

Choose a smooth real order $m$ on $T^*M\setminus 0$, positively homogeneous of degree zero, with $H_p m\le 0$ and $m_u\le m\le m_s$ for constants $m_u\le 0\le m_s$. Require $m=m_s$ near $E_s^*\setminus 0$ and $m=m_u$ near $E_u^*\setminus 0$. Fix open neighborhoods $V_s,V_u$ of their respective directions $L_s,L_u$ at infinity, disjoint from the zero section, on which the corresponding equalities hold.

Choose a self-adjoint, principally scalar weight $F_m\in\bigcap_{\epsilon>0}\Psi_h^\epsilon(M;\operatorname{End}\mathcal E)$ with principal symbol $m(x,\xi)\log|\xi|$ for $|\xi|\ge 1$. Use the space and norm

$$
H_h^m=e^{-F_m}L^2(M;\mathcal E),\qquad
\|u\|_{H_h^m}=\|e^{F_m}u\|_{L^2}.
$$

**Definition.** For $\mu\in\mathbb C$, the absorbed family on this space is

$$
P_{h,Q}(\mu)=P_h-ih\mu-iQ,\qquad
\mathcal D_h^m=\{u\in H_h^m:P_hu\in H_h^m\}.
$$

Here $Q\in\Psi_h^0(M;\operatorname{End}\mathcal E)$ is principally scalar with nonnegative principal symbol. Its elliptic set contains the zero section, and $\mathrm{WF}_h(Q)$ misses $\partial\overline{T^*M}$, $V_s$ and $V_u$.

The dual space for the $L^2$ pairing is denoted by $H_h^{-m}=e^{F_m}L^2$ with norm $\|e^{-F_m}v\|_{L^2}$. For a constant real order $r$, $H_h^r$ uses the ordinary semiclassical Sobolev norm, with Fourier weight $\langle h\xi\rangle^r$ in local charts and frames. In estimates, $O(h^\infty)$ denotes a coefficient bounded by $C_jh^j$ for every integer $j\ge 0$.

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](../anosov-and-contact-flows/anosov-flow-and-hyperbolic-splitting.md)
- [Symplectic lift of an Anosov flow and cotangent hyperbolicity](symplectic-lift-and-cotangent-hyperbolicity.md)
- [Anosov characteristics and the zero section](anosov-characteristics-and-the-zero-section.md)
- [Semiclassical symbol classes and order functions](../../semiclassical-analysis/semiclassical-symbol-classes.md)
- [Semiclassical Weyl quantization and $h$-pseudodifferential operators](../../semiclassical-analysis/semiclassical-weyl-quantization.md)
- [Coordinate invariance and pseudodifferential operators on manifolds](../../elliptic-pseudodifferential-operators/pseudodifferential-operators-on-manifolds.md)

## Proof depends on

None.

## Sources

- S. Dyatlov, *Pollicott–Ruelle resolvent and Sobolev regularity*, Pure and Applied Functional Analysis 8 (2023), 187–213, [arXiv:2108.06611v2](https://arxiv.org/abs/2108.06611v2), Definition 2.5, §§3.1–3.2.1, §4.1 (4.1)–(4.4), §4.2 (4.10)–(4.12) and §4.3 (4.39).
- S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances*, [authors' version 1.0, August 19, 2022](https://math.mit.edu/~dyatlov/res/res_final.pdf), §E.1.8, (E.1.49) and (E.1.51) (Sobolev norm convention) (not read; unverified).
- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Annales de l'ENS 49 (2016), 543–577, [arXiv:1306.4203v4](https://arxiv.org/abs/1306.4203v4), Appendix C.2, p. 30 (essential support of a semiclassical operator).
