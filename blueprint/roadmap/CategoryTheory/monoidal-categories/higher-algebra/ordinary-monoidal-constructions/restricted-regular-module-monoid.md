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

`monObjComapRegular` makes `comapRegular f`, the restriction of the regular `B`-module along `f`, a monoid object in `Mod C A`. Its unit has underlying map `f : A ⟶ B`; its multiplication is `comapRegularMul f`, obtained by descending the multiplication of `B` to the balanced tensor product.
