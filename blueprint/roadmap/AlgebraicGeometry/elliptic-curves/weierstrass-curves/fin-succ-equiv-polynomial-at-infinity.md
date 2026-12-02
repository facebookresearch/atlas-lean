# `h` as a polynomial in `z`

Let `W` be a Weierstrass curve over a commutative ring `R`.
Under `R[z, w] ≃ R[w][z]` (Mathlib's `MvPolynomial.finSuccEquiv`, which keeps `z`, the variable
`0`, as the polynomial variable), `h = w + a₁ z w + a₃ w² - z³ - a₂ z² w - a₄ z w² - a₆ w³` is
sent to `-(z³ + a₂ w z² + (a₄ w² - a₁ w) z - (w + a₃ w² - a₆ w³))`.
