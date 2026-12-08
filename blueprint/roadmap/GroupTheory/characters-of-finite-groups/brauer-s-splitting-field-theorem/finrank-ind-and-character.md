# Character of an induced representation

Let `k` be a field, `G` a finite group, `S ≤ G`
a subgroup and `ρ` a representation of `S` on a finite-dimensional `k`-vector space `W`. Then the
induced representation `Representation.ind S.subtype ρ` (on `k[G] ⊗[k[S]] W`) is
finite-dimensional, of dimension `[G : S] dim W`, and for every system of representatives `r` of
the right cosets `S x` its character at `g : G` is the sum of `χ_W(r g r⁻¹)` over the
representatives `r` with `r g r⁻¹ ∈ S`. When `|S|` is invertible in `k`, it is
`|S|⁻¹ ∑_{x ∈ G, x⁻¹ g x ∈ S} χ_W(x⁻¹ g x)`, the induced class function
`ClassFunction.induced` (the Frobenius formula).

## Sources

- E. Kowalski, *An Introduction to the Representation Theory of Groups*, Graduate Studies in Mathematics 155 (American Mathematical Society, 2014); in the author's 2025 notes, the function model (2.22), Propositions 2.3.11 and 2.3.15, and Proposition 2.7.43 with formula (2.49), over any field.
- P. Webb, *A Course in Finite Group Representation Theory* (Cambridge University Press, 2016), Proposition 4.3.1, the structure of $RG \otimes_{RH} V$ over any commutative ring $R$.
- P. Etingof et al., *Introduction to representation theory*, arXiv:0901.0827v5, Remark 4.30 and Theorem 4.32 with the remark after it (p. 55), for an algebraically closed field, its standing assumption (§1.2).
