# Uniformization of a complex elliptic curve by a normalized period lattice

Let $E$ be an elliptic curve over $\mathbb C$. There is a $\tau\in\mathbb H=\{w\in\mathbb C:\operatorname{Im}w>0\}$ such that $E$ is isomorphic over $\mathbb C$ as an elliptic curve to $E_{\Lambda_\tau}$ for $\Lambda_\tau=\mathbb Z+\mathbb Z\tau$. In particular one can choose a complex Lie group isomorphism

$$
\mathbb C/\Lambda_\tau\simeq E(\mathbb C).
$$

In this normalization the lattice cubic is $Y^2=4X^3-g_2(\tau)X-g_3(\tau)$, with the Eisenstein sums for $\Lambda_\tau$, and $j(E)=j(\Lambda_\tau)$.

## Depends on

- [The j-invariant of the elliptic curve of a lattice](j-invariant-of-the-lattice-cubic.md)
- [Jacobi's product formula for the discriminant of a lattice](../../../../NumberTheory/modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/kronecker-limit-formulas-and-the-discriminant/lattice-discriminant-eta-product.md)
- [The Weierstrass map as an isomorphism of complex Lie groups](weierstrass-map-as-a-complex-lie-isomorphism.md)

## Proof depends on

- [The $j$-invariant is surjective on the upper half-plane](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/surjectivity-of-the-modular-j-function/surjective-j-invariant-of-tau.md)
- [The j-invariant classifies elliptic curves in characteristic different from two and three](geometric-isomorphism-criterion-for-elliptic-curves.md)
- [Every lattice is homothetic to the lattice of a point of the upper half-plane](../../../../NumberTheory/quadratic-forms-sums-of-squares/binary-quaternary-forms/form-classes-and-proper-ideal-classes/exists-is-homothetic-of-tau.md)
- [Isomorphism classes of elliptic curves from complex lattices](classification-of-complex-lattice-curves.md)
- [A short Weierstrass model of a pointed curve of genus one](short-model-of-a-pointed-genus-one-curve.md)
- [Pointed isomorphisms of short Weierstrass cubics](pointed-isomorphisms-of-short-weierstrass-cubics.md)
- [Isogeny of elliptic curves](../../isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md), for additivity of a pointed isomorphism

## Expansion

For a pointed short model $E(a,b)$ of $E$, track the map from the lattice cubic to this model in projective coordinates:

$$
[X:Y:Z]\longmapsto[c^2X:c^3Y/2:Z],\qquad
 a=-c^4g_2(\tau)/4,\quad b=-c^6g_3(\tau)/4,\quad c\in\mathbb C^\times.
$$

Check this map and its inverse at infinity as well as on the affine chart. For a general model, also identify the analytic maps induced by the pointed algebraic identification with $E(a,b)$ and its inverse. Track preservation of the group laws separately from holomorphicity.

## Sources

- J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf#page=54), 2nd ed., World Scientific, 2021, author’s version, Chapter II, Proposition 1.5, p. 49, for additivity, and Theorem 2.1(a)–(b), pp. 50–51, for short models and the scaling between them.
- J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf#page=101), 2nd ed., World Scientific, 2021, author’s version, Chapter III, Theorem 3.10 and its proof, p. 96, and Proposition 3.7 and Corollary 3.9, pp. 95–96.
- A. V. Sutherland, [*18.783 Elliptic Curves*, Lecture 15](https://math.mit.edu/classes/18.783/2025/LectureNotes15.pdf#page=8), MIT, Fall 2025, Corollary 15.12, p. 8, specifically the isomorphism with the curve of $[1,\tau]$ in the proof.
- A. V. Sutherland, [*18.783 Elliptic Curves*, Lecture 14](https://math.mit.edu/classes/18.783/2025/LectureNotes14.pdf#page=8), MIT, Fall 2025, Definition 14.19 and Remark 14.20, p. 8, for the sums on a normalized lattice.
