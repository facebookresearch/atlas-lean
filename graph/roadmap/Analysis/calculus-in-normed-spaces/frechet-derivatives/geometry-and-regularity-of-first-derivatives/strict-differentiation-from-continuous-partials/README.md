# Strict differentiation from continuous partials

Let $E_1,E_2,F$ be normed spaces over a real- or complex-like normed field. Suppose a map $f:E_1×E_2→F$ has both partial Fréchet derivatives throughout a neighbourhood of $u$, and each partial derivative, as a function of both inputs, is continuous at $u$. Then $f$ has a strict derivative at $u$: it sends $(h,k)$ to $D_1f(u)h+D_2f(u)k$.

## Idea

Connect two nearby pairs by changing one coordinate at a time. The two partial linear approximations then apply to separate increments.

## Statements

- [Adding the two partial derivatives](adding-the-two-partial-derivatives.md) (`hasStrictFDerivAt_uncurry_coprod`)
