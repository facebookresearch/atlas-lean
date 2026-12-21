# Infinitesimal Shape Reduction Absorption Iso

If `I` is fully faithful, infinitesimal shape absorbs reduction:
`(U ⋙ L) ⋙ (U ⋙ I) ≅ U ⋙ I` is `Adjunction.Triple.outerCoreflectionReflectionIso` for the triple
`L ⊣ U ⊣ I`, with `L` fully faithful by `Adjunction.Triple.fullyFaithfulEquiv`. Its forward
component at `X` is `I.map (U.map (q.adj₁.counit.app X))` and its inverse component
`I.map (q.adj₁.unit.app (U.obj X))`.
