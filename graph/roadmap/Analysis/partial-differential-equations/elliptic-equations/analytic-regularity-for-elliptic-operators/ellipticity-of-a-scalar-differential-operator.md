# Ellipticity of a scalar differential operator

Let $D$ be a scalar linear differential operator of order $m$ on a smooth real manifold $X$ of dimension $n$. In local coordinates write

$$
D=\sum_{|\alpha|\le m}a_\alpha(x)\partial^\alpha,
\qquad \sigma(D)_x(\xi)=\sum_{|\alpha|=m}a_\alpha(x)\xi^\alpha.
$$

Here $\alpha$ is an $n$-tuple of nonnegative integers, $|\alpha|$ is their sum and $\xi^\alpha=\prod_{j=1}^n\xi_j^{\alpha_j}$. The principal symbol uses the convention of replacing $\partial_j$ by $\xi_j$. The coefficients may be complex valued, but the covector $\xi\in T_x^*X$ is real.

The operator is **elliptic at $x$** if $\sigma(D)_x(\xi)\ne 0$ for every nonzero such covector. It is **elliptic on $X$** if this holds at every point.

## Depends on

- [Manifold of smoothness class n](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md): finite-dimensional real smooth charts without boundary.
- [Tangent space at a point](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/tangent-space-at-a-point.md): the cotangent space is its real dual.
- [Mixed partial derivative](../../../function-spaces/sobolev-embedding-theorem/mixed-deriv.md): coordinate derivatives, componentwise for complex values.

## Proof depends on

- For independence of the chart, the chain rule for the terms of highest order under a coordinate change.

## Sources

- Pavel Etingof, *Representations of Lie groups*, lecture notes, arXiv:2401.01446v3 (21 June 2026), [§6.2, pp. 34–35, through Definition 6.4](https://arxiv.org/pdf/2401.01446v3#page=34), for the symbol on the cotangent space and pointwise and global ellipticity.
- Bill Casselman, *Elliptic differential equations: analyticity*, Essays in analysis (1 May 2012), [§1, pp. 1–2](https://personal.math.ubc.ca/~cass/research/pdf/Analytic.pdf#page=1) for the coordinate convention and [§7, p. 12](https://personal.math.ubc.ca/~cass/research/pdf/Analytic.pdf#page=12) for the change of coordinates.
- Takeshi Kotake and Mudumbai S. Narasimhan, *Regularity theorems for fractional powers of a linear elliptic operator*, Bulletin de la Société Mathématique de France 90 (1962), 449–471, [§2, p. 451, immediately before Theorem 1](https://www.numdam.org/item/BSMF_1962__90__449_0.pdf#page=4), for complex coefficients and real covectors in coordinates.
