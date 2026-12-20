# Action of a differential operator on distributions

Let $U\subseteq\mathbb R^n$ be open and $L$ a linear differential operator of finite order with smooth coefficients on $U$. For $T\in\mathcal D'(U)$, its image $LT\in\mathcal D'(U)$ is defined by testing $T$ on the bilinear formal transpose:

$$
\langle LT,\varphi\rangle=\langle T,L^\top\varphi\rangle
\qquad\big(\varphi\in C_c^\infty(U;\mathbb C)\big).
$$

## Depends on

- [Complex Distribution](../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/subanalytic-sheaves-and-tempered-distributions/tempered-distribution-section-models/complex-distribution.md): take $E=\mathbb R^n$. Sequential continuity on tests means convergence to zero on tests supported in one compact $K\Subset U$ whose derivatives of every order converge uniformly to zero.
- [Formal transpose of a differential operator with smooth coefficients](formal-transpose-of-a-smooth-coefficient-differential-operator.md)
- [Test function on an open set](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): the smoothness and compact-support conditions on the real and imaginary parts of a complex test function.

## Expansion

Attach the extension by duality when the transpose acts sequentially continuously on compactly supported smooth tests (Dyatlov, §7.3, Theorem 7.15 and Remark 7.17, p. 85).

## Sources

- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=37), December 1, 2026, §§2.1–2.2.1, pp. 27–30 (complex tests and sequential continuity); Chapter 3, opening duality formula and its application to smooth-coefficient operators, p. 37; §7.3, Remark 7.17 and (7.24), p. 85 (extension when the transpose preserves tests); §9.1.1, Definition 9.1 and (9.1)–(9.3), p. 97 (mapping properties and transpose).
