# Cokernels of maps between copowers

Let $C$ have zero morphisms, fix an object $R$ and a function $f:A\to B$, and write $R^{(S)}$ for the coproduct of one copy of $R$ for each element of $S$. Assume these coproducts exist for $S=A,B$ and $B\setminus f(A)$. The map $R^{(A)}\to R^{(B)}$ sends the summand at $a$ into the one at $f(a)$. Its cokernel is exhibited by the arrow $R^{(B)}\to R^{(B\setminus f(A))}$ that is zero on summands in $f(A)$ and the corresponding coproduct injection on all other summands.

## Idea

To give a map from the cokernel, choose a map out of each copy indexed by B. The cokernel equation forces the maps on the image of f to be zero and puts no restriction on the others.

## Statements

- [The complement copower gives the cokernel](the-complement-copower-gives-the-cokernel.md) — `CategoryTheory.Limits.isColimitSigmaConstCokernelCofork`.
