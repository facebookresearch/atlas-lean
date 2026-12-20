# Comparing two Weierstrass relations on the same coordinate ring

Let `F` be a field, let
`W` and `W'` be Weierstrass curves over `F`, and let `x', y'` be the coordinate functions in the
affine coordinate ring `A_{W'} = F[x', y'] / (f_{W'})` of `W'`. Let `u₁, u₂ ∈ Fˣ` and
`r, s', t ∈ F`, and suppose that `x̃ = u₁ x' + r` and `ỹ = u₂ y' + s' x' + t` satisfy the
Weierstrass equation of `W` in `A_{W'}`:
`ỹ² + a₁ x̃ ỹ + a₃ ỹ = x̃³ + a₂ x̃² + a₄ x̃ + a₆`.
Then `u₂² = u₁³`; the unit `u = u₂ / u₁` satisfies `u² = u₁` and `u³ = u₂`; and `W' = C • W` for
the variable change `C = (u, r, s, t)` with `s = s' / u² = s' / u₁`, so that `s' = s u²`.

Here `A_{W'}` is `WeierstrassCurve.Affine.CoordinateRing`, `x'` and `y'` are the classes of
`C X` and `Y`, the equation of `W` in `A_{W'}` is that of the base change of `W` to `A_{W'}`, and
`C • W` is Mathlib's action of `WeierstrassCurve.VariableChange` (`x = u² x' + r`,
`y = u³ y' + u² s x' + t`).

## Sources

- J. S. Milne, *Elliptic Curves*, second edition, World Scientific, 2021, author's version <https://jmilne.org/math/Books/EC2.pdf>, Chapter II, proof of Theorem 2.1(b), pp. 50–51 ("any polynomial satisfied by `x', y'` is a multiple of `Y² - X³ - a' X - b'`, from which it follows that `u₂² = u₁³`", in characteristic `≠ 2, 3`), and Theorem 2.4(b) and its proof, pp. 52–53, for general Weierstrass equations over an arbitrary field.
