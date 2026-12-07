# The Weierstrass parametrization is a group isomorphism

Let `L` be a period pair, with lattice `Λ = ℤ ω₁ + ℤ ω₂`, Weierstrass function `℘`, invariants `g₂`, `g₃`, and let
`E_L` be the elliptic curve `y² = x³ - (g₂/4) x - g₃/4` over `ℂ`. Let `Φ(z) = (℘(z), ℘'(z)/2)` for `z ∉ Λ` and
`Φ(z) = O` for `z ∈ Λ`. Then `Φ(z + w) = Φ(z) + Φ(w)` for all `z, w ∈ ℂ` in the group of points of `E_L`, and `Φ`
induces an isomorphism of groups

$$\mathbb{C} / \Lambda \cong E_L(\mathbb{C}).$$

Proof (worked out here): for `w, 2w, z, z ± w ∉ Λ`,
[the addition theorem](addition-theorem-for-the-weierstrass-function.md) gives the first coordinate of `Φ(z + w)` as
the chord-and-tangent sum, and differentiating it in `z` gives the second. A general pair `z, w` reduces to such pairs
by shifting through a `t` outside a countable set, as `Φ(-t) = -Φ(t)`; the cases `z ∈ Λ`, `w ∈ Λ` and `z + w ∈ Λ` follow
from periodicity. The kernel of `Φ` is `Λ`, and `Φ` is onto because every point `(x, y)` of `E_L` has `x = ℘(z)` and
`2y = ℘'(z)` for some `z ∉ Λ`.

## Depends on

This node has no prerequisites.

## Proof depends on

- [The addition theorem for the Weierstrass function](addition-theorem-for-the-weierstrass-function.md)

## Sources

- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009, Proposition VI.3.6, for the
  underlying group isomorphism, in coordinates `y = Y/2`.
- NIST Digital Library of Mathematical Functions, [§23.10](https://dlmf.nist.gov/23.10), equation 23.10.1, for the
  addition law.
