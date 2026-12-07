# Which morphisms over `k'` descend

Let `k'/k` be a finite Galois extension and let `X` and
`Y` be schemes over `k`. A morphism `f' : X_{k'} ⟶ Y_{k'}` between their base changes that lies
over `Spec k'` (`f' ≫ pullback.snd = pullback.snd`) is the base change of a morphism `X ⟶ Y`
over `k` if and only if `galoisSchemeOperator X k' σ ≫ f' = f' ≫ galoisSchemeOperator Y k' σ`
for every `σ ∈ Gal(k'/k)`.
