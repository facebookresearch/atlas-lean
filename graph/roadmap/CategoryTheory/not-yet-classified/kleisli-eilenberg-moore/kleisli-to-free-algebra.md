# Kleisli To Free Algebra

Send `X` to the free algebra `(T.obj X.of, T.μ.app X.of)` and a Kleisli arrow `f : X ⟶ Y`
to the algebra morphism with carrier `T.map f.of ≫ T.μ.app Y.of`.
