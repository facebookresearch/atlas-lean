# Iterated mean integrals of the mutant generations

For an increment density `g` on
`[0, b]` and mutation rates `u : ℕ → ℝ`, `meanFrom b g u 0 λ r = exp (λ r)` and
`meanFrom b g u (k + 1) λ r = u 1 ∫_0^b g(x) ∫_0^r e^{λ s} M(λ + x, r - s) ds dx`
(interval integrals), where `M = meanFrom b g (fun j => u (j + 1)) k`.

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010); arXiv:1003.1927, the mean integrals (3.1) and (4.1).
