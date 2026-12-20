# Separable degree of a polynomial

Let $R$ be a commutative semiring, let $q$ be a natural number, and let $f,g\in R[X]$. Call $g$ a **separable contraction of $f$ at $q$** if both of the following hold:

1. The polynomial $g$ is separable: there are $u,v\in R[X]$ with $ug+vg'=1$, where $g'$ is its formal derivative.
2. For some natural number $m$, the polynomial identity $f(X)=g(X^{q^m})$ holds in $R[X]$.

The substitution changes the variable, not the coefficients. There is no characteristic or irreducibility assumption in this definition. Natural powers use $0^0=1$. At $q=0$, the substitution is $X\mapsto X$ when $m=0$ and $X\mapsto 1$ when $m>0$.

When such a contraction exists, choose one and take its natural degree (zero for the zero polynomial). This number is the **separable degree** attached to that choice. Over a field, if $q$ is its exponential characteristic, all separable contractions of $f$ have the same natural degree.

## Idea

The substitution that expands exponents and the separable polynomial being expanded play different roles. Comparing two such expressions over a field is the step that makes the degree of the contraction intrinsic.

Related reading: [Irreducible polynomials are expansions of separable irreducibles](../exists-irreducible-separable-expand-eq.md), [The separable irreducible underlying an irreducible polynomial is unique](../unique-irreducible-separable-expand-eq.md), [Irreducible polynomials are uniquely expansions of separable irreducibles](../exists-unique-irreducible-separable-expa.md), [Derivative test for an irreducible polynomial](../inseparable-irreducible-and-zero-derivative.md).

## Statements

- [Defining the separable degree using a chosen contraction](degree-of-a-chosen-contraction.md)
- [A separable contraction reverses an exponent substitution](separable-contraction.md) — defines the contraction whose degree is taken.
- [The degree before and after an exponent substitution](degree-before-and-after-expansion.md)
- [At parameter one the separable degree is the original degree](parameter-one.md)
- [Equal expansions of separable polynomials have equal contraction degrees](comparing-two-expansions.md)
- [Any separable contraction computes the same degree over a field](degree-independent-of-contraction.md)

## Sources

- K. Conrad, [*Separability*](https://kconrad.math.uconn.edu/blurbs/galoistheory/separable1.pdf), PDF of 21 March 2025, Theorem A.1 and its proof, p. 10, on a maximal exponent substitution for an irreducible polynomial in positive characteristic.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Proposition 2.20, p. 32, and Definition 2.22 with the paragraph following it, p. 33, on detecting inseparable irreducibles by the exponents in positive characteristic.
