# Kleisli Hom Equiv

The equivalence between morphisms `A ⟶ B` in the Kleisli category of
`Λ.liftMonadToCoalgebra` and the arrows `p : A ⟶ T B` with `Λ.IsCoalgebraCompatible A B p`: a
Kleisli morphism `f` goes to the underlying arrow `f.of.f` of its coalgebra morphism, and a
compatible arrow `p` goes to the Kleisli morphism whose coalgebra morphism has underlying arrow
`p`.
