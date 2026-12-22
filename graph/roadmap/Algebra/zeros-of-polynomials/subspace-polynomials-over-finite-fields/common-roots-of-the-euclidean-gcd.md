# Roots of the Euclidean gcd of two polynomials

Let $K$ be a field with decidable equality. For $f,g\in K[X]$, let $D$ be their gcd as returned by the Euclidean algorithm, without monic normalization. For every $a\in K$,

$$
D(a)=0\quad\Longleftrightarrow\quad f(a)=0\ \text{and}\ g(a)=0.
$$

Here a root means an element where evaluation is zero. This includes $f=g=0$, when $D=0$ and every element is a root.

## Sources

- Mathlib: [Polynomial.isRoot_gcd_iff_isRoot_left_right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/FieldDivision.lean#L486 "Polynomial.isRoot_gcd_iff_isRoot_left_right").
