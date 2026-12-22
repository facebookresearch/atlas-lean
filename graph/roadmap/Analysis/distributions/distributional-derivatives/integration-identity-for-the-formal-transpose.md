# Integration identity for the formal transpose

Let $U\subseteq\mathbb R^n$ be open, and let $L$ be a finite-order linear differential operator with smooth complex coefficients on $U$. For two complex test functions $f,\varphi\in C_c^\infty(U;\mathbb C)$, the bilinear transpose $L^\top$ satisfies

$$
\int_U (Lf)(x)\,\varphi(x)\,dx
   =\int_U f(x)\,(L^\top\varphi)(x)\,dx.
$$

## Depends on

- [Formal transpose of a differential operator with smooth coefficients](formal-transpose-of-a-smooth-coefficient-differential-operator.md)
- [Test function on an open set](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): the real and imaginary parts of each test function.
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Expansion

- Prove that for an open $U\subseteq\mathbb R^n$ and $\varphi,\psi\in C_c^\infty(U)$, $\int_U(\partial_{x_j}\varphi)\,\psi\,dx=-\int_U\varphi\,\partial_{x_j}\psi\,dx$ (Dyatlov, 2026, Section 7.3, Proposition 7.14, pp. 84–85).

## Sources

- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=84), December 1, 2026, §7.3, Definition 7.12, (7.20), p. 84 (two test functions); §2.1, (2.3), p. 28 (integral pairing); §9.1.1, (9.1)–(9.3), p. 97 (the differential operator and its transpose).
