# Character of an induced representation

Let `k` be a field, `G` a finite group, `S ≤ G`
a subgroup and `ρ` a representation of `S` on a finite-dimensional `k`-vector space `W`. Then the
induced representation `Representation.ind S.subtype ρ` (on `k[G] ⊗[k[S]] W`) is
finite-dimensional, of dimension `[G : S] dim W`, and for every system of representatives `r` of
the right cosets `S x` its character at `g : G` is the sum of `χ_W(r g r⁻¹)` over the
representatives `r` with `r g r⁻¹ ∈ S`. When `|S|` is invertible in `k`, it is
`|S|⁻¹ ∑_{x ∈ G, x⁻¹ g x ∈ S} χ_W(x⁻¹ g x)`, the induced class function
`ClassFunction.induced` (the Frobenius formula).

Etingof et al., *Introduction to representation theory*, arXiv:0901.0827v5, Remark 4.30 and
Theorem 4.32 with the remark after it (p. 55).
