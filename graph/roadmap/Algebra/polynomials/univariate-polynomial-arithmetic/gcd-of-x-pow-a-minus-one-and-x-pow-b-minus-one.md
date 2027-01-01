# The greatest common divisor of $X^a-1$ and $X^b-1$

Let $K$ be a field and let $a,b\ge1$ be integers. Then the monic greatest common divisor in $K[X]$ is

$$
\gcd(X^a-1,\,X^b-1)=X^{\gcd(a,b)}-1 .
$$

In particular $X^a-1$ divides $X^b-1$ if and only if $a$ divides $b$. The characteristic of $K$ is arbitrary, also when it divides $a$ or $b$.

## Depends on

- [Polynomials in one variable over a semiring](polynomial-ring.md), here over $K$

## Proof depends on

- [Monic generator of a nonzero polynomial ideal over a field](monic-generator-of-a-polynomial-ideal.md), for the greatest common divisor as the generator of the sum of two ideals

## Expansion

The proof computes with the class of $X$ modulo a common divisor. A source check looks for the statement in the cited book.

## Sources

- R. Lidl and H. Niederreiter, *Finite Fields*, Encyclopedia of Mathematics and its Applications 20, Cambridge University Press, Chapter 3 (not read; unverified), as background.

The proof is derived here.
