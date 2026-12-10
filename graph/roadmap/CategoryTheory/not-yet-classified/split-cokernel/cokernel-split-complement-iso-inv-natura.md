# Cokernel Split Complement Iso inv naturality

In a preadditive category `C`, let `i : Y → X`, `r : X → Y` and
`i′ : Y′ → X′`, `r′ : X′ → Y′` satisfy `i ≫ r = 𝟙 Y` and `i′ ≫ r′ = 𝟙 Y′`.
Put `q = 𝟙 X - r ≫ i`, `q′ = 𝟙 X′ - r′ ≫ i′`, and suppose both cokernels exist.
For `f : X → X′` and `g : Y → Y′` with `q ≫ f = f ≫ q′` and `f ≫ r′ = r ≫ g`,
the canonical comparisons `e : cokernel q ≅ Y` and `e′ : cokernel q′ ≅ Y′` satisfy
`g ≫ e′.inv = e.inv ≫ cokernel.map(q,q′,f,f)`.
