# The canonical morphism for an extension of number fields, uniqueness

For number fields
`L` and `L'` with an `L`-algebra structure on `L'` (so `L'/L` is finite), an `L`-scheme `A`, a
Néron model `M` of `A` over `𝓞_L` and a Néron model `N` of `A ×_L L'` over `𝓞_{L'}`, there is
exactly one `𝓞_{L'}`-morphism `M.model ×_{𝓞_L} 𝓞_{L'} ⟶ N.model` that is the identity of
`A ×_L L'` on generic fibres (read through `genericBaseChangeIso`, `M.genericIso` and
`N.genericIso`); `baseChangeMap` is one.

This is the uniqueness of the map in Deligne, *Preuve des conjectures de Tate et de
Shafarevitch*, Séminaire Bourbaki exp. 616, Remarque after 1.2, p. 27; `A` need not be an
abelian variety.
