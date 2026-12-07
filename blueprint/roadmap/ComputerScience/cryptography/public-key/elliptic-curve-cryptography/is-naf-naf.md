# The right-to-left algorithm computes a non-adjacent form

For an integer `a`, the
right-to-left algorithm stops when `a = 0`; otherwise it emits a digit `d`, namely `0` if `a` is
even and the `d ∈ {-1, 1}` with `d ≡ a (mod 4)` if `a` is odd, and continues with `(a - d) / 2`.
For every integer `a`, the list `naf a` of the digits it emits, least significant first, is a
non-adjacent form of `a`, and its last digit is nonzero when the list is nonempty. In particular
every integer has a non-adjacent form, and every nonzero integer, in particular every positive
integer, has one whose last digit is nonzero.

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Chapter 11 in the author's version 2.0: Algorithm 6 (the algorithm, for `a ≥ 1`) and Exercise 11.1.2 (its output is a non-adjacent form).
