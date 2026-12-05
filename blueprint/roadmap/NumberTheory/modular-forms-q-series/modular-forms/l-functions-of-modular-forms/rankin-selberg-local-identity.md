# The local Rankin–Selberg identity

Let `t, q ∈ ℂ` and let `b : ℕ → ℂ` satisfy `b 0 = 1`,
`b 1 = t` and `b (k + 2) = t b (k + 1) - q b k`. Then, as formal power series,
`(Σ b_k X^k) (Σ (-1)^k b_k X^k) (Σ q^j X^{2j})² = (Σ b_j² X^{2j}) (Σ q^{2j} X^{4j})`.

For a normalized weight-two Hecke eigenform `f` of level `N` with trivial character, so that
`a(1) = 1`, `a(p^{k+2}) = a(p) a(p^{k+1}) - p a(p^k)` for primes `p ∤ N` and
`a(p^{k+2}) = a(p) a(p^{k+1})` for primes `p ∣ N`, the sequence `b_k = a(p^k)` satisfies the
hypotheses with `t = a(p)`, and with `q = p` for `p ∤ N` and `q = 0` for `p ∣ N`. In `X = p^{-s}`
the identity then has the shape of the local factor at `p` of
`L(f, s) L(f ⊗ λ, s) ζ_N(2s - 1)² = R(2s) ζ_N(4s - 2)`, where `λ` is the Liouville function, `ζ_N`
is `ζ` with the Euler factors at the primes dividing `N` omitted, and `R(w) = Σ a(n)² n^{-w}` is
the Rankin–Selberg series of `f`. The theorem proves only the identity of formal power series; it
does not identify these series with Euler factors or prove a global identity of `L`-functions.

## Sources

- recomputed from the Hecke recurrence. With `t = α + β` and `q = αβ`, it is the classical `Σ b_k² Y^k = (1 + qY) / ((1 - α²Y)(1 - qY)(1 - β²Y))` together with `(Σ b_k X^k)(Σ (-1)^k b_k X^k) = 1 / ((1 - α²X²)(1 - β²X²))`.
