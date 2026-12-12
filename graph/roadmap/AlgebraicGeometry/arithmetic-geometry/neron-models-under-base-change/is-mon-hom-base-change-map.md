# The canonical morphism is a homomorphism

Let `A` be a group object over `Spec K`, `M` a
Néron model of `A` over `R` and `N` a Néron model of `A ×_K K'` over `R'`, with group object
structures `gM` on `M.model` and `gN` on `N.model` for which `M.genericIso` and `N.genericIso`
are homomorphisms (`A ×_K K'` carrying the group law transported by pullback). Give
`M.model ×_R R'` the group law transported along the pullback functor (`Functor.grpObjObj`).
Then `baseChangeMap` is a homomorphism of group objects.

This is the statement that the canonical morphism `can_{A,M/K}` is a homomorphism, Chai, *Néron
models for semiabelian varieties: congruence and change of base field*, §1, p. 715, there over a
henselian discrete valuation ring with perfect residue field and for an abelian variety; here
`R`, `R'` are any domains, the extension need not be finite and `A` need not be commutative.
