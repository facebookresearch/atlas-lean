# Reduced Forms Coeffs

The number `b_n`: `b⁰_n` plus, summed over `q ∈ R`, the number of pairs `(x, y)` of coprime
integers with `y > 0` and `q(x, y) = n`; an infinite set of such pairs counts as zero
(`Nat.card`). For positive-definite integral forms (`a > 0` and `b² - 4ac < 0`) every such set
is finite, and the `b_n` are the coefficients of
`B(s) = Σ_{q ∈ R} (a(q)^{-s} + Σ_{(m, n), n ≥ 1, gcd(m, n) = 1} q(m, n)^{-s})`.
