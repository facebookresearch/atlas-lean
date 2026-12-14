# Cokleisli Hom Equiv

The equivalence between morphisms `A ⟶ B` in the co-Kleisli category of
`Λ.liftComonadToAlgebra` and the arrows `p : G A ⟶ B` with `Λ.IsAlgebraCompatible A B p`: a
co-Kleisli morphism `f` goes to the underlying arrow `f.of.f` of its algebra morphism, and a
compatible arrow `p` goes to the co-Kleisli morphism whose algebra morphism has underlying arrow
`p`.
