# Monoid structures on a restricted regular module

The declaration uses the following standing construction hypotheses.

```lean
universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
  {A : C} [MonObj A] [IsCommMonObj A] {B : C} [MonObj B] [IsCommMonObj B]
  (f : A ⟶ B) [IsMonHom f]
```

A commutative monoid `B` under a commutative monoid `A` is a monoid object of `A`-modules, with
multiplication that of `B` on representatives and unit `f : A ⟶ B`.
