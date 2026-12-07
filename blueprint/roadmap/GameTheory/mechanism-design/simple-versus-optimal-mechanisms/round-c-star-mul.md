# The integral constant rounds to `2.62016` at five decimal places

Here `C*` is the
constant `cStar`, equal to two plus the improper integral in `AnonymousPricingConstant`.
Mathlib's `round (10⁵ C*)` is the integer `262016`; `round` rounds a half-integer toward the
larger integer. This is a rounding result, not the equality `C* = 2.62016`.

## Sources

- Unit 12, Problem 12.1 of *Simple versus optimal mechanisms*. The integral is from Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Theorem 1; this rounding follows from `cStar_mem`.
