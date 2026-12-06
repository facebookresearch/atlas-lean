# The addition theorem for the Weierstrass function

Let `L` be a period pair, with lattice `Λ = ℤ ω₁ + ℤ ω₂`, Weierstrass function `℘` and derivative `℘'`. For
`w ∉ Λ` and `z ∉ Λ` with `z + w ∉ Λ` and `z - w ∉ Λ`,

$$\wp(z + w) = \frac{1}{4} \left(\frac{\wp'(z) - \wp'(w)}{\wp(z) - \wp(w)}\right)^2 - \wp(z) - \wp(w).$$

Proof (worked out here): first let `2w ∉ Λ`. For fixed `w`, the difference
`E(z) = ℘(z + w) + ℘(z) + ℘(w) - ¼ ((℘'(z) - ℘'(w)) / (℘(z) - ℘(w)))²` is an elliptic function. Its only possible poles
are at `Λ`, `w + Λ` and `-w + Λ`, and at each of them `E` agrees on a punctured neighbourhood with an analytic
function: at `0` by the Laurent expansions `℘(z) = z⁻² + O(z²)` and `℘'(z) = -2z⁻³ + O(z)`, at `w` because the
quotient is a quotient of slopes with `℘'(w) ≠ 0`, and at `-w` because the double poles of `℘(z + w)` and of the
squared quotient cancel, by a second-order expansion. So `E` is
[an elliptic function without poles](elliptic-functions-without-poles-are-constant.md), hence constant, and its limit
at `0` is `0`. For a half-period `w` (`w ∉ Λ`, `2w ∈ Λ`) and `z` as in the statement, `℘(z) ≠ ℘(w)`, and for `w'` near `w`
the points `w'`, `z + w'` and `z - w'` stay outside `Λ` and `℘(z) ≠ ℘(w')`; both sides are continuous in `w'` there, and
the identity holds for the `w'` near `w` with `2w' ∉ Λ`, so it holds at `w` by continuity.

## Depends on

This node has no prerequisites.

## Proof depends on

- [Elliptic functions without poles are constant](elliptic-functions-without-poles-are-constant.md)

## Sources

- NIST Digital Library of Mathematical Functions, [§23.10](https://dlmf.nist.gov/23.10), §23.10(i), equation 23.10.1.
