# A star-shaped finite curve has native homology zero

For a closed finite-piece curve γ in an open star-shaped U and its normalized native path p, IsHomologousToZero p U holds.

## Proof sketch

The path trace is inside U by its construction. For every a∉U, the scalar function z↦(z-a)^-1 is holomorphic on U. Apply the Banach-valued Cauchy theorem with F=C to get its finite curve integral0. The exact finite/native winding comparison makes windingNumber p a=0. These two conditions are precisely the native homology-zero definition.

## Depends on

- [Affine comparison of finite-interval and native path integrals](finite-interval-native-path-integral-comparison.md)
- [The native closed-path homology-zero predicate](native-closed-path-homology-zero.md)

## Proof depends on

- [Banach-valued Cauchy theorem on a star-shaped domain](../../../operator-theory/strongly-continuous-semigroups/analytic-semigroups/contour-construction/banach-cauchy-starshaped.md)

## Sources

- Roland Schnaubelt, Spectral Theory, Karlsruhe Institute of Technology summer2025 lecture notes, dated30 July2025 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/st-skript.pdf), §5.1, Banach curve integrals and scalarization, equations(5.1)–(5.2), printed p.109.
- Atlas-Lean at public revision 80de01e6e54dd59556ce1e37960ff140876e5524, existing project mathematical source — [source edition](https://github.com/facebookresearch/atlas-lean/blob/80de01e6e54dd59556ce1e37960ff140876e5524/MathlibExt/Analysis/Complex/CauchyHomology.lean), Complex.IsHomologousToZero and the actual scalar Cauchy formula hypotheses, lines86–91 and281–288.
