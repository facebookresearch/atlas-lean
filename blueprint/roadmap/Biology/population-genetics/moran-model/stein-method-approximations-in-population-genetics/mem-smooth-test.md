# Mem Smooth Test

Membership in the Stein test-function class `H₂`: `h` is differentiable on `ℝ` with
Lipschitz continuous derivative, and the essential-supremum norms of `h'` and `h''` are
at most `1`. Since `h'` is Lipschitz, `h''` exists Lebesgue almost everywhere, and
`deriv (deriv h)` is that almost-everywhere second derivative (Mathlib's `deriv` is junk
`0` off the differentiable locus, which does not affect almost-everywhere statements).
