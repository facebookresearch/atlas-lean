# Commutation in the qudit error group

Let `p` be a prime, `F` a finite field with `q = p ^ m` elements (an algebra over `ZMod p`),
`tr : F → ZMod p` its trace, `ω = e ^ (2 π i / p)`, and for `a, b ∈ F ^ n` let
`X(a) Z(b) = X(a₁) Z(b₁) ⊗ ⋯ ⊗ X(aₙ) Z(bₙ)` on `(ℂ ^ q) ^ ⊗ n` (`quditPauli`), where
`X(a) |x⟩ = |x + a⟩` and `Z(b) |x⟩ = ω ^ tr (b x) |x⟩`. Two elements `ω ^ c X(a) Z(b)` and
`ω ^ c' X(a') Z(b')` of the error group `G_n` commute exactly when the trace-symplectic form
`tr (b · a' - b' · a)` vanishes.

## Sources

- A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070, Section II, Corollary 4.
