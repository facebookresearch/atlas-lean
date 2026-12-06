# The generic fibre of the scheme theoretic closure of a closed subscheme of the generic fibre

**The generic fibre of the scheme theoretic closure of a closed subscheme of the generic
fibre.** Let `R` be a domain with fraction field `K`, `p : 𝒳 ⟶ Spec R` a scheme over `Spec R` with
generic fibre `𝒳_K = 𝒳 ×_{Spec R} Spec K` and projection `j = pullback.fst p _ : 𝒳_K ⟶ 𝒳`, and
`F` a closed subscheme of `𝒳_K`, cut out by the ideal sheaf `I`, such that `F ⟶ 𝒳` is
quasi-compact. Let `𝒦` be the scheme theoretic image of `F ⟶ 𝒳`, cut out by the kernel
`(I.subschemeι ≫ j).ker`. Then the generic fibre `𝒦_K = j⁻¹ 𝒦` of `𝒦`, the closed subscheme of
`𝒳_K` cut out by `(I.subschemeι ≫ j).ker.comap j`, is `F`.

The Stacks Project, Lemma 29.26.16 (Tag 081I), applied to the flat morphism `j`, which is moreover
a monomorphism.
