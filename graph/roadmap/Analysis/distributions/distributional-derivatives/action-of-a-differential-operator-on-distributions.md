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

- Prove that if $U\subseteq\mathbb R^n$ and $V\subseteq\mathbb R^m$ are open, $A\colon C_c^\infty(V)\to\mathcal D'(U)$ is a sequentially continuous linear operator and its transpose is a sequentially continuous operator $A^t\colon C_c^\infty(U)\to C^\infty(V)$, then $A$ has a unique sequentially continuous extension $\mathcal E'(V)\to\mathcal D'(U)$, given by $(\tilde A v,\psi)=(v,A^t\psi)$ (Dyatlov, 2026, Section 7.3, Theorem 7.15 and (7.24), pp. 85–86).
- Prove that if moreover $A^t$ maps $C_c^\infty(U)$ sequentially continuously into $C_c^\infty(V)$, the same formula extends $A$ to an operator $\mathcal D'(V)\to\mathcal D'(U)$ (stated without proof in Dyatlov, 2026, Section 7.3, Remark 7.17, p. 85).

## Sources

- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=37), December 1, 2026, §§2.1–2.2.1, pp. 27–30 (complex tests and sequential continuity); Chapter 3, opening duality formula and its application to smooth-coefficient operators, p. 37; §7.3, Remark 7.17 and (7.24), p. 85 (extension when the transpose preserves tests); §9.1.1, Definition 9.1 and (9.1)–(9.3), p. 97 (mapping properties and transpose).
