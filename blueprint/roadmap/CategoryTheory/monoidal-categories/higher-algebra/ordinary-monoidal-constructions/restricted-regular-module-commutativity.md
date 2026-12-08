# Commutativity of a restricted regular module monoid

The declaration uses the following standing construction hypotheses.

```lean
universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
  {A : C} [MonObj A] [IsCommMonObj A] {B : C} [MonObj B] [IsCommMonObj B]
  (f : A ⟶ B) [IsMonHom f]
```

`isCommMonObjComapRegular` gives `IsCommMonObj (comapRegular f)`: the monoid structure on the restriction of the regular `B`-module along `f` is commutative in `Mod C A`.
