# Fibers of the cube difference in characteristic two

The derivative of cubing in a nonzero direction takes each value in its image exactly twice. Its image is an affine translate of a specified binary-linear image, not necessarily the set of all nonzero elements.

Let $n\ge1$ and let $K$ be a field with $2^n$ elements and characteristic two. Set $F:K\to K$, $F(x)=x^3$. For every $a\in K\setminus\{0\}$ let $L_a:K\to K$ be $L_a(x)=ax^2+a^2x$, considered over $\mathbb F_2$. It is linear with kernel $\{0,a\}$. For every $b\in K$ the full fiber count is

$$
\#\{x\in K:F(x+a)+F(x)=b\}=
\begin{cases}2& b\in a^3+\operatorname{im}(L_a),\\0& b\notin a^3+\operatorname{im}(L_a).\end{cases}
$$

Here $a^3+\operatorname{im}(L_a)=\{a^3+L_a(y):y\in K\}$ has $2^{n-1}$ elements. In any binary basis for $K$, **cubing** is therefore APN. The fiber statement does not assert that cubing is bijective. As checks, the four-element field has only $0$ and $1$ as cubes, whereas cubing on the eight-element field is a permutation. See the separate [criterion for monomial permutations](../../../../FieldTheory/finite-fields/permutation-polynomials/is-permutation-polynomial-x-pow-iff-copr.md).

## Depends on

- [Differential uniformity of a binary map](differential-uniformity.md)

## Proof depends on

- [Differential uniformity of a binary map](differential-uniformity.md)

## Sources

- [Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf), §§11.3, 11.5.2 (Gold powers, specialize the exponent to 3) and §§14.1, 14.4 (finite fields and monomial permutations).
