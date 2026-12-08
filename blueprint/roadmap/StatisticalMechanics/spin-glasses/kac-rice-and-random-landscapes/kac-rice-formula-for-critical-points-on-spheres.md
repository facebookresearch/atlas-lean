# Kac–Rice formula for critical points on spheres

For a smooth Gaussian field $H$ on the sphere $S^{N-1}(r)$ with non-degenerate gradient and Hessian joint laws, the Kac–Rice formula expresses the expected number of critical points in a Borel energy/index set as a surface integral of conditional $|\det \nabla_{\mathbb{S}}^2 H|$.

Let $N \ge 2$ and $r > 0$, and let $H : S^{N-1}(r) \to \mathbb{R}$ be a $C^2$ random field (in particular, a smooth Gaussian field with deterministic smooth drift). Let $\mathcal{A} = (U_\alpha, \Psi_\alpha)_{\alpha \in I}$ be a finite smooth atlas of $S^{N-1}(r)$, and assume that in every local coordinate chart:

- $H$ is almost surely $C^2$, with continuous second derivatives satisfying the Adler–Taylor modulus-of-continuity condition (automatic for smooth Gaussian fields with $C^4$ covariance kernel);
- for every $\sigma \in S^{N-1}(r)$, the Riemannian gradient $\nabla_{\mathbb{S}} H(\sigma)$ in an orthonormal tangent frame has a continuous non-degenerate Lebesgue density $p_{\nabla_{\mathbb{S}} H(\sigma)}$ on $\mathbb{R}^{N-1}$, bounded uniformly in a neighborhood of $0$;
- for every $\sigma \in S^{N-1}(r)$, the conditional law of $(H(\sigma), \nabla_{\mathbb{S}}^2 H(\sigma))$ given $\nabla_{\mathbb{S}} H(\sigma) = y$ is continuous in $y$ near $0$.

**Theorem (Kac, 1943; Rice, 1944; Adler–Taylor, Theorem 12.1.1; Azaïs–Wschebor, Theorem 6.2).** For every Borel set $B \subset \mathbb{R}$, every measurable region $D \subset S^{N-1}(r)$, and every index set $K \subset \{0, 1, \dots, N - 1\}$, the expected number of critical points of $H$ in $D$ with value in $B$ and Morse index in $K$ satisfies the exact *Kac–Rice formula*

$$
\mathbb{E}\biggl[\sum_{\sigma \in D :\, \nabla_{\mathbb{S}} H(\sigma) = 0} \mathbf{1}\bigl\{H(\sigma) \in B,\, i(\nabla_{\mathbb{S}}^2 H(\sigma)) \in K\bigr\}\biggr]
= \int_{D} \mathbb{E}\Bigl[\bigl|\det \nabla_{\mathbb{S}}^2 H(\sigma)\bigr|\, \mathbf{1}\bigl\{H(\sigma) \in B,\, i(\nabla_{\mathbb{S}}^2 H(\sigma)) \in K\bigr\} \;\Big|\; \nabla_{\mathbb{S}} H(\sigma) = 0\Bigr]\, p_{\nabla_{\mathbb{S}} H(\sigma)}(0)\, d\mathcal{H}^{N-1}(\sigma),
$$

where $d\mathcal{H}^{N-1}$ denotes the $(N - 1)$-dimensional Riemannian surface area measure on $S^{N-1}(r)$ and $\det \nabla_{\mathbb{S}}^2 H(\sigma)$ is evaluated in any orthonormal frame of $T_\sigma S^{N-1}(r)$.

When the law of $H$ is $O(N)$-isotropic on $S^{N-1}(r)$ and $D = S^{N-1}(r)$, the integrand is independent of $\sigma$, reducing the integral to $\operatorname{Area}(S^{N-1}(r))$ times the single-point conditional expectation at the north pole $r e_N$.

## Depends on

- [Riemannian gradient and Hessian on the sphere](riemannian-gradient-and-hessian-on-the-sphere.md): Riemannian gradient $\nabla_{\mathbb{S}} H$ and Hessian $\nabla_{\mathbb{S}}^2 H$ on $S^{N-1}(r)$
- [Bulinskaya nondegeneracy lemma for smooth random fields](bulinskaya-nondegeneracy-lemma.md): almost-sure absence of degenerate critical points on $S^{N-1}(r)$

## Proof depends on

- [Riemannian gradient and Hessian on the sphere](riemannian-gradient-and-hessian-on-the-sphere.md): local coordinate representation of critical points via $\nabla_{\mathbb{S}} H = 0$
- [Bulinskaya nondegeneracy lemma for smooth random fields](bulinskaya-nondegeneracy-lemma.md): isolation of critical points and finiteness on compact charts

## Sources

- M. Kac, "On the average number of real roots of a random algebraic equation", *Bulletin of the American Mathematical Society* 49 (1943), 314–320, [doi:10.1090/S0002-9904-1943-07912-8](https://doi.org/10.1090/S0002-9904-1943-07912-8).
- S. O. Rice, "Mathematical Analysis of Random Noise", *Bell System Technical Journal* 23 (1944), 282–332, [doi:10.1002/j.1538-7305.1944.tb00874.x](https://doi.org/10.1002/j.1538-7305.1944.tb00874.x).
- R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Theorem 12.1.1, [doi:10.1007/978-0-387-48116-6](https://doi.org/10.1007/978-0-387-48116-6).
- J.-M. Azaïs and M. Wschebor, *Level Sets and Extrema of Random Processes and Fields*, Wiley, 2009, Theorem 6.2, [doi:10.1002/9780470434642](https://doi.org/10.1002/9780470434642).
- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, Lemma 3.1, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
