# Internal-Hom pullback maps preserve Kan fibrations

Fix a universe u. For simplicial sets A,B,E,F in that universe, a monomorphism i:A→B, a Kan fibration p:E→F, and any chosen internal-Hom pullback datum, the induced map Map(B,E)→Map(A,E)×_(Map(A,F))Map(B,F) is a Kan fibration. Here Kan fibration means the right lifting property against every positive-dimensional horn.

## Sources

- Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842, AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/PushoutProduct.lean#L73), Lines73–96; all four object binders, Mono i, Fibration p and the full chosen PullbackObjObj datum retained.
