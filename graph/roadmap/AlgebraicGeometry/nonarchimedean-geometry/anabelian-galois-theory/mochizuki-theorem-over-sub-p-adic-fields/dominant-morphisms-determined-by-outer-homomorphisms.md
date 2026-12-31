# A dominant morphism to a hyperbolic curve is determined by its outer homomorphism

Let $p$ be a prime, $k$ a [sub-$p$-adic field](embedding-witnesses-for-sub-p-adic-fields.md), $X$ a smooth geometrically connected
variety over $k$ and $Y$ a [hyperbolic curve](../hyperbolic-curves-and-isomorphism-conjecture.md) over $k$.

**Theorem.** The [natural map](outer-homomorphism-of-a-dominant-morphism.md)

$$\Phi^{(p)}_{X,Y} \colon \operatorname{Hom}_k^{\mathrm{dom}}(X, Y) \to \operatorname{Hom}^{\mathrm{open,out}}_{G_k}(\Pi_X, \Pi_Y^{(p)})$$

is injective: if $f, g \colon X \to Y$ are dominant $k$-morphisms and the homomorphisms
$\Pi_X \to \Pi_Y^{(p)}$ that they induce are conjugate by an element of $\Delta_Y^{(p)}$, then $f = g$.

This is the injectivity half of [Mochizuki's Hom-theorem](hom-theorem-for-smooth-varieties.md), and it uses no
$p$-adic Hodge theory.

## Depends on

- [Sub-$p$-adic field](embedding-witnesses-for-sub-p-adic-fields.md)
- [The open outer homomorphism of a dominant morphism to a hyperbolic curve](outer-homomorphism-of-a-dominant-morphism.md)
- [Hyperbolic curves and Grothendieck's anabelian Hom/Isom conjecture](../hyperbolic-curves-and-isomorphism-conjecture.md), for hyperbolic curves

## Proof depends on

- [Étale fundamental group of a curve over an algebraically closed field of characteristic zero](fundamental-group-of-a-curve-in-characteristic-zero.md),
  for a connected finite étale Galois covering of $Y_{\bar k}$ of $p$-power degree whose smooth compactification
  has genus at least $2$; $f$ and $g$ lift to it, with the same outer homomorphism, on a common covering of
  $X_{\bar k}$
- [Riemann–Hurwitz for curves in characteristic zero](../../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/arakelov-invariants/riemann-hurwitz-in-characteristic-zero.md), for that genus
- [Rational maps from a smooth variety to an abelian variety extend](../../../abelian-varieties/rational-maps-to-abelian-varieties-extend.md),
  for the extension of a morphism from a smooth curve to its smooth compactification
- [Universal property of the Jacobian](../../../algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-curves/exists-unique-of-curve-comp.md), [Multiplication by n as a Galois covering](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/multiplication-by-n-as-a-galois-covering.md) and
  [Homomorphisms of abelian varieties are determined by their action on Tate modules](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/homomorphisms-of-abelian-varieties-and-tate-modules.md),
  for two morphisms from $X_{\bar k}$ to the Jacobian $J$ of a curve that agree at one point and induce the same
  homomorphism to the $p$-adic Tate module of $J$: they agree on every smooth curve that maps to
  $X_{\bar k}$ through that point, so they are equal
- [Torelli theorem for smooth projective curves](../../../hodge-theory/variations-of-hodge-structure/torelli-theorem-for-curves.md),
  its uniqueness clause: a curve of genus at least $2$ in its Jacobian is mapped to itself by no translation other
  than the identity, since that translation would give an automorphism that acts trivially on the Jacobian

## Expansion

A good expansion starts by checking the statement against the passage of the source given below, for the geometrically pro-$p$ quotient of the target and for
every field allowed here. It then
has pages for

- the reduction to a target whose compactification has genus at least $2$, by a covering of $p$-power degree to which both morphisms lift;
- two morphisms to an abelian variety that agree at one point and induce the same map to its $p$-adic Tate module;
- the translations of a Jacobian that map the curve to itself.

## Sources

- Shinichi Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138
  (1999), 319–423 ([doi:10.1007/s002220050381](https://doi.org/10.1007/s002220050381)), Theorem 14.1, first paragraph of the proof (not read; unverified).
