# Turnstile stream under an explicit bound

The promise that every coordinate of the
frequency vector stays in `{-M, …, M}` after every prefix of the updates `u` (in particular
at the end), for the bound `M` given as a parameter (H. Jowhari, M. Sağlam and G. Tardos,
PODS 2011, arXiv:1012.4889, Section 1). The number of updates is not bounded. The
`M = poly(n)` promise is asymptotic on the family of streams as `n` varies; see
`IsPolyBounded`.
