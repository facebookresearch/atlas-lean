# Is Equivalence comonad Comparison

For an adjoint triple `t : F ⊣ G ⊣ H` between categories `C` and `D` with the same morphism
universe `v`, if `G : D ⥤ C` reflects isomorphisms and `D` has equalizers of `G`-cosplit pairs
(`Comonad.HasEqualizerOfIsCosplitPair G`), then `Comonad.comparison t.adj₂ : D ⥤
t.adj₂.toComonad.Coalgebra` is an equivalence.
