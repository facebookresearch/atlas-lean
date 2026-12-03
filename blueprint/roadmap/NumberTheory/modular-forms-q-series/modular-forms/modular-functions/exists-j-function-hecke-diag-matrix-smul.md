# The conjugates of `j(Nτ)` in normal form

Let `N > 0` and `γ ∈ SL₂(ℤ)`, and let
`!![a, b; 0, d]` be the matrix in `C_N` corresponding to the right coset `Γ₀(N) γ` under
`WLight.gamma0RightCosetsEquiv`. Then `a, d > 0`, `a d = N`, and for every `τ` in the upper
half-plane

`j(N γτ) = j((aτ + b)/d)`,

where `j = E₄³/Δ` is `WLight.jFunction`, `Nτ` is `ModularForm.heckeDiagMatrix N • τ` and
`(aτ + b)/d` is `ModularForm.upperTriangularGL a b d _ • τ`.

## Sources

- J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), proof of Theorem 6.1, p. 89, after (12) ("`j(Nγz) = j((az + b)/d)` for some integers `a, b, d` with `ad = N`"), cited as stated.
