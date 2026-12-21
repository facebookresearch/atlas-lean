# Interchange Iso

For an invertibly copointed endofunctor `D` with counit isomorphism `e = D.counitIso` and an
endofunctor `F`, the natural isomorphism `D ⋙ F ≅ F ⋙ D` whose component at `X` is
`F e_X ≫ e⁻¹_{F X} : F (D X) ⟶ D (F X)`, with inverse `e_{F X} ≫ F e⁻¹_X`.
