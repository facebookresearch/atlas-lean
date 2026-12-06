# The coprime representation numbers of a positive definite form

Let
`q(m, n) = a m² + b m n + c n²` with integers `a > 0` and `b² - 4ac < 0`, and let `r*_q(k)` be the
number of `(m, n) ∈ ℤ × ℤ_{≥1}` with `gcd(m, n) = 1` and `q(m, n) = k`. Then for `Re s > 1` the
series `Σ_k r*_q(k) k^{-s}` converges absolutely, and

$$\zeta(2s) \Bigl(a^{-s} + \sum_{k \ge 1} r^*_q(k) k^{-s}\Bigr) = a^{-s} \zeta(2s) +
  \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}} q(m, n)^{-s}.$$

Here `gcd(m, n) = 1` is `IsCoprime m n`, `q(m, n)` is
`MetaMathlibExt.binaryFormValue (a, b, c) m n`, `n ≥ 1` on the right is written `k + 1` for
`k : ℕ`, and `ζ` is Mathlib's `riemannZeta`. Background, not proved here: when `-d` is a field
discriminant with `d > 4`, Oesterlé's expansion (1.3.2) of `ζ_K(s)/ζ(2s)` (§1.3, p. 312) has
`a^{-s} + Σ r*_q(k) k^{-s}` as the term of a reduced form `q` of discriminant `-d`, and the identity
is his passage from (1.3.2) to (1.3.1). For instance, for `q = m² + n²` (`d = 4`) the
coefficient at `1` of this series is `2`, against `1` in `ζ_{ℚ(i)}(s)/ζ(2s)`.

## Sources

- recomputed from J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, (1.3.1) and (1.3.2) (§1.3, p. 312).
