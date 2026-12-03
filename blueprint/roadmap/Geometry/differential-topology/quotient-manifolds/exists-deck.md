# Exists deck

Let `f : M → N` be a `C^n` local diffeomorphism between `C^n` manifolds (for any manifold
structure on `N`). Then any two points `x, y` of `M` with `f x = f y` are related by a local deck
transformation: a map `φ : M → M` that is `C^n` at `x`, sends `x` to `y` and satisfies
`f ∘ φ = f` near `x`. Hence the hypothesis of
`IsLocalHomeomorph.isLocalDiffeomorph_chartedSpaceOfRightInverse` is necessary for its
conclusion.
