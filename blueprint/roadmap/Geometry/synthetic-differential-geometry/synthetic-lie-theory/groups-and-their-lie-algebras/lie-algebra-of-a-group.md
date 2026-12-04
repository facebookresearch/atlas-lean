# The Lie algebra of a microlinear group

Work in a topos with a commutative ring object $R$ satisfying the
Moerdijk–Reyes generalized KL axiom, and use MR microlinearity throughout.
Put $D=\{d\in R:d^2=0\}$. All constructions are internal and parameterwise.

For a microlinear group $G$ the tangent module is
$\mathfrak g=T_eG=\{\xi:D\to G:\xi(0)=e\}$. Give it the tangent-module
operations and define the positive commutator bracket by
$$
[\xi,\eta](d_1d_2)=\xi(d_1)\eta(d_2)\xi(d_1)^{-1}\eta(d_2)^{-1}.
$$
Property W makes this a unique tangent vector. This page constructs the
module and bracket; their Lie identities are the separate theorem on the
next page. No exponential map or identity inferred from characteristic zero
is assumed here.

## Depends on

- [Microlinear groups](microlinear-group.md)
- [Tangent spaces of an infinitesimally linear object are modules](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-spaces-are-modules.md)
- [Property W](../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/property-w.md)

## Proof depends on

- [MR microlinearity gives Property W](mr-microlinear-il-w.md)
- [MR microlinearity supplies infinitesimal linearity](../../connections-and-metric-geometry/bundle-connections-and-curvature/supporting-results/mr-microlinear-implies-infinitesimal-linear.md)

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer,
  1991, §V.1, Proposition 1.3 and Theorem 1.6 construction. [DOI](https://doi.org/10.1007/978-1-4757-4143-8).
- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §4.9, (4.9.3), for the positive convention. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
  These locators refer to the August 7, 2009 beta; print numbering remains to verify.
