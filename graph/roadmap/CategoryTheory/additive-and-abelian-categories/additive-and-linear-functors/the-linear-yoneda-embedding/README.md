# The linear Yoneda embedding

Let $R$ be a ring and $C$ an $R$-linear preadditive category. The linear Yoneda functor takes $X$ to the presheaf of left $R$-modules $Y\mapsto\operatorname{Hom}(Y,X)$. Restriction along an arrow is precomposition; an arrow out of $X$ acts by postcomposition. The modules have underlying types in the hom universe of $C$.

## Idea

Bilinearity is what lets this construction remember scalars as well as addition: precomposing a scaled arrow is the same as scaling its restriction.

## Statements

- [The linear Yoneda embedding: definition](statement.md) — `CategoryTheory.linearYoneda`.
