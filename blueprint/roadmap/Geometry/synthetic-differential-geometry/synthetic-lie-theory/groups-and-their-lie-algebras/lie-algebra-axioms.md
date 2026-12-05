# T_e G is a Lie algebra

Work in a topos with a commutative ring object $R$ satisfying the
Moerdijk–Reyes generalized KL axiom, and use MR microlinearity throughout.
Put $D=\{d\in R:d^2=0\}$. All constructions are internal and parameterwise.

For a microlinear group $G$, its tangent bracket is $R$-bilinear and satisfies

$$
[\xi,\eta]+[\eta,\xi]=0,\qquad
[\xi,[\eta,\zeta]]+[\eta,[\zeta,\xi]]+[\zeta,[\xi,\eta]]=0.
$$

The Lie-axiom convention here is exactly antisymmetry plus cyclic Jacobi,
as in MR V.1.6. Over arbitrary $R$, it does not silently infer $[\xi,\xi]=0$
from antisymmetry or claim compatibility with a LieRing API requiring that
extra law in characteristic two. The bilinearity proof uses the Euclidean
tangent-module theorem before applying homogeneity-to-linearity.

## Depends on

- [The Lie algebra of a microlinear group](lie-algebra-of-a-group.md)
- [Microlinear groups](microlinear-group.md)
- [MR microlinearity gives Property W](mr-microlinear-il-w.md)
- [MR microlinearity supplies infinitesimal linearity](../../connections-and-metric-geometry/bundle-connections-and-curvature/supporting-results/mr-microlinear-implies-infinitesimal-linear.md)

## Proof depends on

- [Tangent fibres of an MR-microlinear object are Euclidean](../../connections-and-metric-geometry/bundle-connections-and-curvature/supporting-results/mr-tangents-are-euclidean.md)
- [Tangent fibres of MR microlinear objects are microlinear](mr-tangent-fibres-microlinear.md)
- [Homogeneity forces a map of modules to be linear](../../microlinearity-and-tangent-bundles/directional-derivatives/homogeneity-forces-linearity.md)

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer,
  1991, §V.1, Theorem 1.6 and Propositions 1.4–1.5. [DOI](https://doi.org/10.1007/978-1-4757-4143-8).
