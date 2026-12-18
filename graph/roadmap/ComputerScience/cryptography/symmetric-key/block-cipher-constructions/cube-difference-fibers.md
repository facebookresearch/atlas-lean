# Fibers of the cube difference in characteristic two

For cubing on a finite field of characteristic two, a nonzero input difference gives a row with only zeros and twos. The statement specifies how many outputs occur, not which outputs they are.

Let $n\ge1$, let $K$ be a field of cardinality $2^n$ and characteristic two, and set $F(x)=x^3$ on $K$. For $a,b\in K$ let $d_F(a,b)$ denote the number of $x\in K$ satisfying $F(x+a)+F(x)=b$. For every $a\ne0$,

$$
\bigl(\forall b\in K,\ d_F(a,b)\in\{0,2\}\bigr)
\quad\text{and}\quad
\#\{b\in K:d_F(a,b)=2\}=2^{n-1}.
$$

These are counts of first inputs, not probabilities. Equivalently, cubing is almost perfect nonlinear in binary coordinates. Bijectivity is not a hypothesis or a conclusion; whether the power map permutes the field is a [separate criterion](../../../../FieldTheory/finite-fields/polynomials-over-finite-fields/permutation-polynomials/is-permutation-polynomial-x-pow-iff-copr.md).

## Depends on

- [Differential uniformity of a binary map](differential-uniformity.md)

## Proof depends on

- [Differential uniformity of a binary map](differential-uniformity.md)

## Sources

- [Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf), §3.4.1, Definition 41 (the zero-or-two fiber counts and the derivative image size); §§11.3 and 11.5.2 (cubing as the Gold power with exponent $2^1+1$).
