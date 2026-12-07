# Infinitesimal Reduction Shape Absorption Iso

If `I` is fully faithful, reduction absorbs infinitesimal shape:
`(U ⋙ I) ⋙ (U ⋙ L) ≅ U ⋙ L` is `Adjunction.Triple.outerReflectionCoreflectionIso` for the triple
`L ⊣ U ⊣ I`. Its forward component at `X` is `L.map (q.adj₂.counit.app (U.obj X))` and its
inverse component `L.map (U.map (q.adj₂.unit.app X))`.
