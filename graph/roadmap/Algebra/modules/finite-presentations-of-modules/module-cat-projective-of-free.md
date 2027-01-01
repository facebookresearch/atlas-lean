# Modules with a basis are projective

Let $R$ be a ring with identity and $M$ a left $R$-module with a basis indexed by a set $I$, possibly empty or infinite. Then $M$ is projective in the category of left $R$-modules: for each epimorphism $p:E\to X$ and each morphism $f:M\to X$ in that category there exists a morphism $h:M\to E$ with $p\circ h=f$.

## Sources

- Mathlib, [`ModuleCat.projective_of_free`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Projective.lean#L48-L56) and [`CategoryTheory.Projective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Preadditive/Projective/Basic.lean#L47-L48).
