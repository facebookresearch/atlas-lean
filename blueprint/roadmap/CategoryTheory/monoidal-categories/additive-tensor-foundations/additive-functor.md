# Additive functors

A functor $F:\mathcal C\to\mathcal D$ between ordinary preadditive categories is additive when each map on morphism groups preserves addition:

$$
F(f+g)=F(f)+F(g)
$$


for every pair of parallel morphisms $f,g$. This makes each morphism map a homomorphism of abelian groups, including preservation of zero and additive inverses.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.Functor.Additive](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Preadditive/AdditiveFunctor.lean), the named declaration and its defining fields or comparison construction.
