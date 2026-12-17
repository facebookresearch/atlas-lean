# Jet Restriction Of Factorization comp counit

Restriction commutes with the counits of `pullback ηK ⊣ pushforward ηK` and
`pullback η ⊣ pushforward η` (the counits of `jetComonad ηK` and `jetComonad η`): for
`h : ηK ≫ q = η`,
`jetRestrictionOfFactorization ηK q η h ≫ (ExponentiableMorphism.pullbackPushforwardAdj ηK).counit =
(ExponentiableMorphism.pullbackPushforwardAdj η).counit`.
