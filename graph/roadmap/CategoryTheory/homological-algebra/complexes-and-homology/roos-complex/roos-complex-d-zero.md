# Roos Complex d zero π

For an arrow `f : X ⟶ Y` of `I`, displayed as the opposite one-chain `F`,
the degree-zero differential projected to `F` is the `X`-projection followed by
`M.map f`, minus the `Y`-projection: `π_X ≫ M.map f - π_Y`.
For a general `F : ComposableArrows Iᵒᵖ 1`, this is
`roosπ M (δ₀ F) ≫ M.map ((F.map' 0 1).unop) -
roosπ M (δ₁ F) ≫ M.map ((faceLeftHom (1 : Fin 2) F).unop)`.
