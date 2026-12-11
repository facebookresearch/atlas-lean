# Polynomially bounded family

A bound function `M : ℕ → ℕ` has polynomial growth when
two constants bound every value: `M n ≤ c * n ^ d + c` for all `n`, with `c` and `d` fixed
before `n` varies. This is the `M = poly(n)` promise of the turnstile model (H. Jowhari,
M. Sağlam and G. Tardos, PODS 2011, arXiv:1012.4889, Section 1), which constrains a family
of streams indexed by `n`, not one stream at one fixed `n`.
