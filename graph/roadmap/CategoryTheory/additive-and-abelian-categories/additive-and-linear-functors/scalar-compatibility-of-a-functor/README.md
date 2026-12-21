# Scalar compatibility of a functor

Let $R$ be a semiring and $F:C\to D$ a functor between $R$-linear preadditive categories. Mathlib’s linearity condition requires $F(rf)=rF(f)$ for every morphism $f$ and scalar $r$. The predicate imposes no separate additivity hypothesis on $F$.

## Idea

Scalar compatibility can be tested against scalar multiples of identities: any scalar multiple of an arrow can be formed by composing with such an endomorphism.

## Statements

- [Scalar compatibility of a functor: definition](statement.md) — `CategoryTheory.Functor.Linear`.
