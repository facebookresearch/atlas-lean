# Exactness of complex interpolation

Let $(A_0,A_1)$ and $(B_0,B_1)$ be compatible complex Banach couples and let
$0<\theta<1$. If a linear map $T:A_0+A_1\to B_0+B_1$ maps $A_j$ into $B_j$
with norm at most $M_j\ge0$ for $j=0,1$, then its restriction to the complex
interpolation spaces satisfies
$\|Ta\|_{[B_0,B_1]_\theta}\le M_0^{1-\theta}M_1^\theta\|a\|_{[A_0,A_1]_\theta}$.
Positive powers of zero are zero.

## Idea

Represent a vector by a holomorphic strip function. The three-lines inequality
transfers the two endpoint bounds to evaluation inside the strip.

## Statements

- [Exactness of complex interpolation](interpolated-operator-bound.md)
- [Calderón’s strip-function space](strip-function-space.md) defines the function space used to interpolate.
- [Completeness of the strip-function space](strip-function-space-complete.md) gives the complete ambient function space.
- [Complex interpolation spaces](interpolation-space.md) defines the evaluation quotient and its norm.
- [Complex interpolation spaces are Banach](interpolation-space-complete.md) supplies completeness of that quotient.
- [Hadamard three-lines inequality](three-lines.md) controls evaluation from the two boundary bounds.

## Sources

- Jöran Bergh and Jörgen Löfström, *Interpolation Spaces: An Introduction*, Springer-Verlag, 1976, Theorem 4.1.2 and proof, printed p. 88; [checked edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf).
