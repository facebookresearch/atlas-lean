# Total Functor

For `A : C ⥤ Type w`, the functor `(A.Elements ⥤ Type w) ⥤ Over A` sending `N` to
`Over.mk (totalπ N)` and `τ : N ⟶ N'` to the morphism over `A` whose component at `X` is
`⟨a, n⟩ ↦ ⟨a, τ.app (X, a) n⟩`.
