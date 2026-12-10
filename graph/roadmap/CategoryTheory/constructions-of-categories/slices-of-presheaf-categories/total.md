# Total

For `N : A.Elements ⥤ Type w`, the total functor `C ⥤ Type w`. It sends `X` to the dependent
sum `Σ a : A.obj X, N.obj (X, a)` and `f : X ⟶ Y` to
`⟨a, n⟩ ↦ ⟨A.map f a, N.map (homMk f rfl) n⟩`.
