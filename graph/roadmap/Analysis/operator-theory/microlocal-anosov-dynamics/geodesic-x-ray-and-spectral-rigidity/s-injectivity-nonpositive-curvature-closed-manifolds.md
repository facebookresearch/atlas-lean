# Solenoidal injectivity on closed manifolds of nonpositive curvature

On any closed smooth Riemannian manifold $(M, g)$ of dimension $n \ge 2$ with Anosov geodesic flow and nonpositive sectional curvature $K \le 0$ (in particular, any closed negatively curved manifold), the closed-geodesic X-ray transform $I_m$ is solenoidally injective for symmetric tensors of every order $m \ge 0$.

Let $(M, g)$ be a closed smooth Riemannian manifold of dimension $n \ge 2$ with nonpositive sectional curvature $K \le 0$ everywhere and Anosov unit geodesic flow (for example, any closed manifold with strictly negative sectional curvature $K < 0$).

**Theorem (Croke–Sharafutdinov, Paternain–Salo–Uhlmann).** For every integer $m \ge 0$, the closed-geodesic X-ray transform $I_m$ on $(M, g)$ is $s$-injective: if $f \in C^\infty(M; S^m T^*M)$ integrates to zero along every closed geodesic of $(M, g)$, then $f \equiv 0$ when $m = 0$, and there exists $p \in C^\infty(M; S^{m-1} T^*M)$ such that $f = D p$ when $m \ge 1$.

## Expansion

- **Smooth Livšic reduction.** On each connected component, use the linked transitivity and smooth Livšic results to obtain $u\in C^\infty(SM)$ with $Xu=\pi_m^*f$. Here $\pi_m^*f(x,v)=f_x(v,\ldots,v)$, with $\pi_0^*f(x,v)=f(x)$. The transform $I_mf$ records averages over primitive periodic orbits: for a primitive orbit $\gamma$ of length $\ell(\gamma)$, the integral of $\pi_m^*f$ over its $j$-fold iterate is $j\,\ell(\gamma)\,I_mf(\gamma)$, which vanishes when the data vanish.
- **Fiberwise harmonic splitting.** Set $u_k=P_ku$ using the harmonic projections. The adjacent-degree lemma gives $Xu_k=X_-u_k+X_+u_k$. The reconstruction $u=\sum_{k\ge 0}u_k$ in $L^2(SM)$ uses completeness of the spherical harmonics on each round fiber and integration over $M$; completeness is separate from the adjacent-degree lemma.
- **Localized Pestov identity and tail vanishing.** The degreewise identity is Proposition 3.4, with $-(RZ,Z)_{L^2}\ge 0$ for sections $Z(x,v)\perp v$ when $K\le 0$. For $m\ge 2$, establish the estimate for the full tail $w=\sum_{k\ge m}u_k$ used in Section 10, including the gradient estimate behind it. Prove the commutator $[X,\Delta_v]=2\operatorname{div}^v\nabla^h+(n-1)X$ from Lemma 3.5, where $\operatorname{div}^v$ is divergence along the round fibers. In the Section 10 argument, the tail estimate and commutator reduce $w$ to degree $m+1$ with $X_+w=0$. The raising-kernel theorem then gives $w=0$.
- **Tensor reconstruction and low orders.** For $m\ge 1$, justify choosing the transport solution with parity $(-1)^{m-1}$ under $v\mapsto -v$. After tail vanishing, identify a solution of this parity and degree at most $m-1$ with $\pi_{m-1}^*p$, and use $X\pi_{m-1}^*p=\pi_m^*(Dp)$ to conclude $f=Dp$. Give separate arguments for $m=1$ and for the function case $m=0$, whose conclusion is $f=0$; Section 1 cites the low-order results rather than proving them.

## Depends on

- [Tensorial geodesic X-ray transform and solenoidal injectivity](geodesic-x-ray-transform-and-s-injectivity.md)
- [Pestov energy identity on unit tangent bundles](pestov-energy-identity.md)
- [Smooth Livšic regularity theorem](../anosov-and-contact-flows/smooth-livsic-theorem.md)

## Proof depends on

- [Tensorial geodesic X-ray transform and solenoidal injectivity](geodesic-x-ray-transform-and-s-injectivity.md)
- [Pestov energy identity on unit tangent bundles](pestov-energy-identity.md)
- [Smooth Livšic regularity theorem](../anosov-and-contact-flows/smooth-livsic-theorem.md)
- [Ergodicity of volume-preserving Anosov flows and mixing of contact Anosov flows](../anosov-and-contact-flows/volume-ergodicity-and-contact-mixing.md)
- [Raising and lowering parts of the geodesic derivative](geodesic-harmonic-mode-splitting.md)
- [The geodesic derivative maps a harmonic mode to adjacent degrees](geodesic-derivative-adjacent-degrees.md)
- [Pestov identity in one fiberwise harmonic degree](pestov-identity-in-harmonic-degree.md)
- [Vanishing of the raising kernel in nonpositive curvature](raising-kernel-nonpositive-curvature.md)

## Sources

- C. B. Croke and V. A. Sharafutdinov, *Spectral rigidity of a compact negatively curved manifold*, Topology 37 (1998), no. 6, 1265–1273, Theorem 1.3, [DOI: 10.1016/S0040-9383(97)00086-4](https://doi.org/10.1016/S0040-9383(97)00086-4).
- G. P. Paternain, M. Salo, and G. Uhlmann, *Invariant distributions, Beurling transforms and tensor tomography in higher dimensions*, Math. Ann. 363 (2015), no. 1–2, 305–362, Theorem 1.1 and Proposition 3.5, [DOI: 10.1007/s00208-015-1169-0](https://doi.org/10.1007/s00208-015-1169-0).
- G. P. Paternain, M. Salo, and G. Uhlmann, "Invariant distributions, Beurling transforms and tensor tomography in higher dimensions", Math. Ann. 363 (2015), 305–362, doi:10.1007/s00208-015-1169-0, Section 3, Proposition 3.4 and Lemma 3.5; Section 4, Lemmas 4.3 and 4.4; Section 10, proof of Theorem 10.1.

