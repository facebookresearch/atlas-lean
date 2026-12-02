# Christol's criterion for N-integrality of hypergeometric series

Christol's criterion (Delaygue–Rivoal–Roques, Theorem 3, after Christol). For multisets
`α = (α_1, …, α_r)`, `β = (β_1, …, β_s)` of rationals none of which lies in `ℤ_{≤ 0}`, let
`F_{α,β}(z) = ∑_n (α_1)_n ⋯ (α_r)_n / ((β_1)_n ⋯ (β_s)_n) z^n`, with `(x)_n` the ascending
Pochhammer symbol (no `1/n!`); call `F_{α,β}` `N`-integral if `F_{α,β}(Cz) ∈ ℤ[[z]]` for some
rational `C > 0`. Let `d` be the lcm of the denominators of all `α_i`, `β_j`; let `⟨x⟩` be the
element of `(0, 1]` with `x - ⟨x⟩ ∈ ℤ`; order the reals by `x ≼ y` iff `⟨x⟩ < ⟨y⟩` or
(`⟨x⟩ = ⟨y⟩` and `x ≥ y`); and let `ξ_{α,β}(a, x) = #{i : aα_i ≼ x} - #{j : aβ_j ≼ x}` (with
multiplicity). Then `F_{α,β}` is `N`-integral if and only if `ξ_{α,β}(a, x) ≥ 0` for every
`a ∈ {1, …, d}` coprime to `d` and every real `x`.

## Sources

- E. Delaygue, T. Rivoal, J. Roques, *On Dwork's `p`-adic formal congruences theorem and hypergeometric mirror maps*, Mem. Amer. Math. Soc. **246** (2017), no. 1163, Theorem 3; G. Christol, *Fonctions hypergéométriques bornées*, Groupe de Travail d'Analyse Ultramétrique **14** (1986–1987), exp. 8, 1–16.
