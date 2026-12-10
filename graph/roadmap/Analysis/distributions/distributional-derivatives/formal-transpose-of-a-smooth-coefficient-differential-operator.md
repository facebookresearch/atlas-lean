# Formal transpose of a differential operator with smooth coefficients

Let $U\subseteq\mathbb R^n$ be open and let $m$ be a nonnegative integer. In coordinates, write a linear differential operator on $U$ as

$$
L f=\sum_{|\alpha|\le m}a_\alpha\,\partial^\alpha f,
\qquad a_\alpha\in C^\infty(U;\mathbb C).
$$

Here $\alpha$ is an $n$-tuple of nonnegative integers, $|\alpha|$ is their sum, and $\partial^\alpha$ is the corresponding mixed partial derivative. With the bilinear pairing of functions against tests, the formal transpose sends $\varphi\in C_c^\infty(U;\mathbb C)$ to

$$
L^\top\varphi=\sum_{|\alpha|\le m}(-1)^{|\alpha|}\partial^\alpha(a_\alpha\varphi).
$$

The derivatives act on the coefficient as well as the test function; no coefficient is conjugated.

## Depends on

- [Test function on an open set](../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): the smoothness and compact-support conditions on the real and imaginary parts of a complex test function.
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Mixed Partial](../spaces-of-test-functions/mixed-partial.md)

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, Chapter 40, Lemma 40.4, the defining display for the formal adjoint at the bottom of printed p. 849 (bilinear convention of Example 40.3).
