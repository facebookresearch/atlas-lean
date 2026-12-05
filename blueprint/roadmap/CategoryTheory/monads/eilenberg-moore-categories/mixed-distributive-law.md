# Mixed Distributive Law

A mixed distributive law of a monad `T`, with unit `η` and multiplication `μ`, over a comonad
`G`, with counit `ε` and comultiplication `δ`, on `C`: a natural transformation
`Λ : G ⋙ T ⟶ T ⋙ G`, with components `Λ_X : T (G X) ⟶ G (T X)`, such that for every `X`

* `η_{G X} ≫ Λ_X = G η_X`,
* `μ_{G X} ≫ Λ_X = T Λ_X ≫ Λ_{T X} ≫ G μ_X`,
* `Λ_X ≫ ε_{T X} = T ε_X`,
* `Λ_X ≫ δ_{T X} = T δ_X ≫ Λ_{G X} ≫ G Λ_X`.
