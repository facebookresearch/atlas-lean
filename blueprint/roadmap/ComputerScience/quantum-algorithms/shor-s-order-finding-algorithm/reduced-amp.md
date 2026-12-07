# Reduced amplitude of an outcome

For `q r k : ℕ` and an integer `t`,
`reducedAmp q r k t = (1 / q) ∑_{b = 0}^{⌊(q - k - 1) / r⌋} exp (2 π i b t / q)`, the amplitude
inside Shor's expression (5.7) with `t` in place of `{rc}_q`. Here `q - k - 1` is natural-number
subtraction, truncated at `0`, and `/` is floor division. When `k < r` and `k < q` the terms
correspond to the `a < q` with `a ≡ k (mod r)`, through `a = b r + k`.
