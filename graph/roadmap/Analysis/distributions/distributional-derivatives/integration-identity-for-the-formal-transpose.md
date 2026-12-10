# Integration identity for the formal transpose

Fix a nonnegative integer $m$. Let $U\subseteq\mathbb R^n$ be open and $L=\sum_{|\alpha|\le m}a_\alpha\partial^\alpha$ a linear differential operator with smooth coefficients on $U$. For every $f\in C^m(U;\mathbb C)$ and $\varphi\in C_c^\infty(U;\mathbb C)$, the following identity holds with Lebesgue measure and the bilinear formal transpose $L^\top$:

$$
\int_U (Lf)(x)\,\varphi(x)\,dx
   =\int_U f(x)\,(L^\top\varphi)(x)\,dx.
$$

## Depends on

- [Formal transpose of a differential operator with smooth coefficients](formal-transpose-of-a-smooth-coefficient-differential-operator.md)
- [Test function on an open set](../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): the smoothness and compact-support conditions on the real and imaginary parts of a complex test function.
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Mixed Partial](../spaces-of-test-functions/mixed-partial.md)

## Expansion

Attach the coordinate integration-by-parts identity with a compactly supported test function that Driver iterates in the proof of Lemma 40.4, p. 850.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, Chapter 40, Lemma 40.4, printed p. 849 and proof on p. 850; Example 40.3(1), p. 849, for the integral pairing.
