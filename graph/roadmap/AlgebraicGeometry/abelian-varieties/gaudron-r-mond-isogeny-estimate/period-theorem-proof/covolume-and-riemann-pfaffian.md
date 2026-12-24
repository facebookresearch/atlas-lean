# Covolume and the Pfaffian of the Riemann form

Let $A$ be a complex abelian variety of dimension $g$ and $L$ an ample line bundle on $A$.
Write $\Omega_A \subset t_A$ for the period lattice in the tangent space at the origin. For the
Riemann form $H$ of $L$, linear in the second argument, put $G = \operatorname{Re} H$ and
$E = \operatorname{Im} H$. Measure covolume as the volume of a fundamental parallelepiped for
the real inner product $G$.

For any ordered $\mathbb{Z}$-basis $b = (b_1, \ldots, b_{2g})$ of $\Omega_A$, let
$M_b = (E(b_i,b_j))_{i,j=1}^{2g}$. Use the Pfaffian convention

$$\operatorname{Pf}(M_b) = \frac{1}{g!} E^{\wedge g}(b_1, \ldots, b_{2g}),$$

where $E^{\wedge g}$ is the exterior product of $g$ copies of the alternating form $E$.
Then

$$\operatorname{covol}_G(\Omega_A) = \lvert\operatorname{Pf}(M_b)\rvert.$$

For $g = 0$ the empty exterior product and the volume of a point are both $1$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), over $\mathbb{C}$
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md), for the polarization defined by $L$
- [The exponential and the lattice of periods](../autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md), for $t_A$ and $\Omega_A$
- [The Riemann form of an invertible sheaf](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md), for $H$
- [The Riemann form is positive definite exactly for ample sheaves](../autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md), for the inner product $G$

## Proof depends on

- [Hermitian and Kähler manifolds](../../../hodge-theory/kahler-hodge-theory/hermitian-and-kahler-manifolds.md), for the volume form of the flat torus in terms of its fundamental form

## Sources

- C. Schnell, [*Complex Manifolds*](https://www.math.stonybrook.edu/~cschnell/pdf/notes/complex-manifolds.pdf),
  Stony Brook lecture notes, Fall 2024, Class 9, p. 33, (9.2) and the Hermitian conventions;
  Class 10, pp. 36–37, Wirtinger's volume formula and Example 10.1 (volume of a flat complex
  torus). In Schnell's notation the Hermitian form is $h(u,v) = H(v,u)$ and the fundamental
  form is $\omega = -\operatorname{Im} h = E$. The Pfaffian here denotes the value of
  $\omega^{\wedge g}/g!$ on the ordered period basis.
