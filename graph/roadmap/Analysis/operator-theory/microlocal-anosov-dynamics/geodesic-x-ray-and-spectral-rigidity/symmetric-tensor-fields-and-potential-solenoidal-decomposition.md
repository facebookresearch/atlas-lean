# Symmetric tensor fields and solenoidal-potential decomposition

Every $L^2$ symmetric covariant $m$-tensor field $f$ on a compact smooth Riemannian manifold $(M, g)$ (closed or with smooth boundary) decomposes uniquely and orthogonally as $f = f^s + D p$, where $f^s$ is divergence-free (solenoidal) and $p$ is a symmetric $(m - 1)$-tensor vanishing on $\partial M$.

Let $(M, g)$ be a compact smooth Riemannian manifold of dimension $n \ge 2$ (either closed without boundary, or compact with smooth boundary $\partial M$), and let $m \ge 1$ be an integer. Write $C^\infty(M; S^m T^*M)$ for smooth symmetric covariant $m$-tensor fields on $M$, with unit-bundle pullback $(\pi_m^* f)(x, v) = f_x(v, \dots, v)$ on $SM$. Define the **symmetrized covariant derivative** $D = \sigma \circ \nabla$ and its formal $L^2$-adjoint $-\delta = D^*$ (the **divergence**):

$$
D : C^\infty(M; S^{m-1} T^*M) \longrightarrow C^\infty(M; S^m T^*M), \qquad \delta : C^\infty(M; S^m T^*M) \longrightarrow C^\infty(M; S^{m-1} T^*M),
$$

characterized on $SM$ by $X(\pi_{m-1}^* p) = \pi_m^*(D p)$.

**Theorem (Solenoidal-potential decomposition).** For every integer $m \ge 1$ and every $k \ge 0$ (including $k = \infty$), every $f \in H^k(M; S^m T^*M)$ admits a decomposition

$$
f = f^s + D p,
$$

where $f^s \in H^k(M; S^m T^*M)$ satisfies $\delta f^s = 0$ (solenoidal) and $p \in H^{k+1}(M; S^{m-1} T^*M)$ satisfies $p|_{\partial M} = 0$ (when $\partial M \neq \emptyset$). The solenoidal part $f^s$ and the potential part $D p$ are uniquely determined and $L^2$-orthogonal; on a manifold with nonempty boundary, $p$ itself is unique (while on a closed manifold, $p$ is unique modulo Killing tensor fields $\ker D$).

## Depends on

- [Canonical contact structure on the unit tangent bundle](../anosov-and-contact-flows/canonical-contact-structure-on-unit-tangent-bundle.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)

## Proof depends on

- [Canonical contact structure on the unit tangent bundle](../anosov-and-contact-flows/canonical-contact-structure-on-unit-tangent-bundle.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)
- [Atkinson's compact-parametrix characterization](../../compact-and-fredholm/atkinson-compact-parametrix.md)

## Sources

- V. A. Sharafutdinov, *Integral Geometry of Tensor Fields*, VSP, 1994, Theorem 3.3.2, [DOI: 10.1515/9783110900095](https://doi.org/10.1515/9783110900095).
- G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric Inverse Problems: With Emphasis on Two Dimensions*, Cambridge University Press, 2023, Theorem 6.4.4, [DOI: 10.1017/9781009039901](https://doi.org/10.1017/9781009039901).
