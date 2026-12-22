# Concat comp whisker Left

Left whiskering by a concatenation `p.comp q` is conjugate, by the concatenation associator, to
whiskering by `q` and then by `p`:
`(concatWhiskerLeftFunctor a c d (p.comp q)).map η = α_{p,q,r}.hom ≫ p ◁ (q ◁ η) ≫ α_{p,q,r'}.inv`,
where `α = concatAssociatorNatIso a b c d` and `p ◁ –` is `(concatWhiskerLeftFunctor _ _ _ p).map`.
