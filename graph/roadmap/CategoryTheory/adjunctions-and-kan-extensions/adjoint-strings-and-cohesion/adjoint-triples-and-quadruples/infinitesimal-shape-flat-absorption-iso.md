# Infinitesimal Shape Flat Absorption Iso

If `I` is fully faithful, infinitesimal shape absorbs infinitesimal flat:
`(V ⋙ I) ⋙ (U ⋙ I) ≅ V ⋙ I` is `Adjunction.Triple.coreflectionReflectionIso` for the triple
`U ⊣ I ⊣ V`. Its forward component at `X` is `I.map (q.adj₂.counit.app (V.obj X))` and its
inverse component `q.adj₂.unit.app (I.obj (V.obj X))`.
