# Uniqueness of the canonical morphism

Let `φ : Spec R' ⟶ Spec R` and
`ψ : Spec K' ⟶ Spec K` commute with the generic points, `A` a `K`-scheme, `M` a Néron model of `A`
over `R` and `N` a Néron model of `A ×_K K'` over `R'`. There is exactly one `R'`-morphism
`e : M.model ×_R R' ⟶ N.model` whose generic fibre is the identity of `A ×_K K'`, that is,
`e_{K'}` followed by `N.genericIso` equals `genericBaseChangeIso` followed by the base change of
`M.genericIso`; `baseChangeMap` is such a morphism (`baseChangeMap_generic`).

This is the uniqueness in the characterization of the canonical morphism in Chai, *Néron models
for semiabelian varieties: congruence and change of base field*, §1, p. 715, there over a
henselian discrete valuation ring with perfect residue field and for an abelian variety `A`;
here `R`, `R'` are any domains, the extension need not be finite, `A` is any `K`-scheme and
Néron models are locally of finite type (`NeronModel`).
