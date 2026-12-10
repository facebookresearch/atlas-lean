# The second, third and fourth derivatives of `Γ` at `1`

With `γ` the Euler–Mascheroni
constant and `ζ` the Riemann zeta function,

$$\Gamma''(1) = \gamma^2 + \zeta(2), \qquad
  \Gamma'''(1) = -\gamma^3 - 3\gamma\zeta(2) - 2\zeta(3),$$



$$\Gamma''''(1) = \gamma^4 + 6\gamma^2\zeta(2) + 8\gamma\zeta(3) + 3\zeta(2)^2 + 6\zeta(4).$$

Mathlib's `Real.eulerMascheroniConstant_eq_neg_deriv` is `Γ'(1) = -γ`.
