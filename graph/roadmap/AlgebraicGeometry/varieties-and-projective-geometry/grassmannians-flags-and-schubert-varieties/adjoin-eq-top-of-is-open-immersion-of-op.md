# Chart coordinates generate the ring of a Grassmannian chart

Let `Gr` be a scheme over `Spec R` with, for every `R`-algebra `A`, a map `pt A` sending
each point of `Module.Grassmannian A (A ⊗[R] M) k` to a morphism `Spec A ⟶ Gr` over `Spec R`,
natural along injective `R`-algebra maps (`hpt`), and let `V x` be the open of `Gr` through
which exactly the morphisms of the points of the chart at `x` factor (`hVchart`).
If `g : ι → M` together with `x` spans `M` and `N` is a point over `S` whose morphism
`Spec S ⟶ Gr` is an open immersion with image `V x`, then the chart coordinates of the
`g a`, the coefficients `c i` with `∑ j, c j • N.mkQ (1 ⊗ₜ x j) = N.mkQ (1 ⊗ₜ g a)`,
generate `S` as an `R`-algebra. The source states the special case where `Gr` represents the
Grassmannian functor naturally in `A` (each `pt A` a bijection, natural along all `R`-algebra
maps) and `g` alone spans `M`.
