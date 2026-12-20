# Scalar compatibility of a functor: definition

Let $R$ be a semiring and $F:C\to D$ a functor between $R$-linear preadditive categories. Mathlib’s linearity condition requires $F(rf)=rF(f)$ for every morphism $f$ and scalar $r$. The predicate imposes no separate additivity hypothesis on $F$.

Source: Mathlib, [`CategoryTheory.Functor.Linear`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Linear/LinearFunctor.lean#L35 "CategoryTheory.Functor.Linear").
