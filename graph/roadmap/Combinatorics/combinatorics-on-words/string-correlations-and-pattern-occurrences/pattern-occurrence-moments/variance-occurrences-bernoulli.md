# Exact second-moment identity for weighted pattern occurrences

For any real weights `q` summing to `1` on a finite alphabet, any pattern `H` of length `m ≥ 1`,
and every `n ≥ 2m - 1`, writing `P(H) = ∏_j q(h_j)` and `E[X] = ∑_w (∏_i q(w_i)) X(w)` for the sum
weighted by word products, we have `E[O_n²] - (E[O_n])² = n c_1 + c_2` with
`c_1 = P(H)(2A(1) - 1 - (2m - 1)P(H))` and
`c_2 = P(H)((m - 1)(3m - 1)P(H) - (m - 1)(2A(1) - 1) - 2A'(1))`.

When `q ≥ 0`, `q` is a probability law and the identity gives the exact variance of `O_n(H)` in a
Bernoulli text (Régnier and Szpankowski 1998, Theorem 2.2 (i), equations (14)–(16) with
`E_1 = E_2 = 0`, which assumes a probability law `q ≥ 0` and `n P(H) → ∞`); the general finite-`n`
identity for arbitrary real weights `q` summing to `1` is proved here.

## Sources

- Régnier and Szpankowski (1998), Theorem 2.2 (i).
