# Right cosets of `Γ₀(N)` and `C_N`

For `N > 0`, the right cosets `Γ₀(N) γ` of `Γ₀(N)`
in `SL₂(ℤ)` are in bijection with `C_N`: the coset of `γ` is sent to the unique `M ∈ C_N` such
that `!![N, 0; 0, 1] γ = δ M` for some `δ ∈ SL₂(ℤ)`
(`WLight.gamma0RightCosetsEquiv_mk_eq_iff`).

So a set `{γ₁, …, γₙ}` of right coset representatives of `Γ₀(N)` gives the matrices
`!![N, 0; 0, 1] γᵢ ∈ SL₂(ℤ) Mᵢ` with `{M₁, …, Mₙ} = C_N`.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 19, Definition 19.15, p. 7: "The modular polynomial ΦN is the minimal polynomial of jN over C(j)", written as `ΦN(Y) = ∏ᵢ (Y − jN(γᵢ τ))` "where {γ1, . . . γn} is a set of right coset representatives for Γ0(N)"; with `jN(τ) = j(Nτ)` (Theorem 19.13, p. 6), and `N` viewed as the matrix `!![N, 0; 0, 1]` in the proof of Theorem 19.14, p. 7.
