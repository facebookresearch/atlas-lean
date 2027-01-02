# Kähler identities for bundle-valued forms

Let $(X,\omega)$ be a Kähler manifold of complex dimension $n$ and $F$ a holomorphic vector
bundle of finite rank with a smooth Hermitian metric $h$. Write $D=D'+D''$ for the Chern
connection, the connection preserving $h$ whose $(0,1)$ part $D''=\bar\partial_F$ acts by
$\bar\partial$ on the coefficients in a holomorphic frame. On smooth $F$-valued forms of type
$(p,q)$, the two parts raise $p$ and $q$, respectively, by one. The curvature $\Theta_{F,h}$ is
the endomorphism-valued $(1,1)$-form acting by

$$\Theta_{F,h}\wedge u=D^2u=(D'D''+D''D')u.$$

Let $L u=\omega\wedge u$ and let $\Lambda_\omega$ be its pointwise adjoint. Use $D'^*$ and
$D''^*$ for the formal adjoints with respect to the integral of the pointwise Hermitian pairing
against $dV_\omega=\omega^n/n!$, tested on compactly supported forms. With $[S,T]=ST-TS$ in
the following formulas, the four identities on smooth $F$-valued forms are

$$[D''^*,L]=iD',\qquad [D'^*,L]=-iD'',$$

$$[\Lambda_\omega,D'']=-iD'^*,\qquad [\Lambda_\omega,D']=iD''^*.$$

Here $0\le p,q\le n$ and a form space outside this range is zero. Neither compactness nor
completeness of $X$ is required.

## Depends on

- [Hermitian and Kähler manifolds](../../hodge-theory/kahler-hodge-theory/hermitian-and-kahler-manifolds.md)
- [Vector bundles with smooth transition maps](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/smooth-vector-bundles/vector-bundle-with-cn-transition-maps.md),
  with holomorphic transition maps here
- [Covariant derivative on a vector bundle](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/covariant-derivatives-and-affine-connections/covariant-derivative/covariant-derivative-on-a-vector-bundle.md),
  for the underlying connection on sections
- [Dolbeault complex and cohomology](../../hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md),
  for bidegrees and the coefficient differential
- [Lefschetz operators on forms](../../hodge-theory/kahler-hodge-theory/kahler-lefschetz-operators-and-sl2-action.md),
  acting on the form factor
- [Hermitian Laplacians and the Dolbeault Hodge theorem](../../hodge-theory/kahler-hodge-theory/hermitian-laplacians-and-dolbeault-hodge-theorem.md),
  for the scalar pairing, Hodge star and formal adjoints, not the compact Hodge decomposition

## Proof depends on

- [Kähler identities](../../hodge-theory/kahler-hodge-theory/kahler-identities.md), for the scalar
  calculation with constant metrics in the proof of (4.5)
- [Hermitian and Kähler manifolds](../../hodge-theory/kahler-hodge-theory/hermitian-and-kahler-manifolds.md),
  for holomorphic coordinates in which the base metric is constant to first order

## Sources

- J.-P. Demailly, *L² Vanishing Theorems for Positive Line Bundles and Adjunction Theory*,
  CIME lectures, Cetraro, 1994, [arXiv:alg-geom/9410022v3](https://arxiv.org/abs/alg-geom/9410022v3)
  (28 February 1995), §3, (3.1)–(3.3), (3.5′), (3.5″), (3.6) and (3.7), pp. 22–24;
  §4, pp. 26–28, especially (4.5) and its proof sketch, p. 28.
