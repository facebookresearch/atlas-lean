# Fourier transform of mixed partial derivatives of a Schwartz function

Let $f:\mathbb R^n\to\mathbb C$ be smooth and satisfy the Schwartz condition: for each pair of multi-indices $\beta,\gamma\in\mathbb N_0^n$, the function $x\mapsto x^\beta\partial^\gamma f(x)$ is bounded. Here $x^\beta=\prod_{j=1}^n x_j^{\beta_j}$ and $\partial^\gamma$ takes $\gamma_j$ derivatives in coordinate $j$. Use the Fourier transform

$$
\widehat h(\xi)=(2\pi)^{-n/2}\int_{\mathbb R^n}h(x)e^{-ix\cdot\xi}\,dx
$$

with Lebesgue measure. For every $\alpha\in\mathbb N_0^n$ and every $\xi\in\mathbb R^n$, the transform of the mixed partial is

$$
\widehat{\partial^\alpha f}(\xi)
=\left(\prod_{j=1}^n(i\xi_j)^{\alpha_j}\right)\widehat f(\xi).
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Bounded functions](../../partial-differential-equations/singularity-formation-for-the-euler-equations/is-bounded-fun.md)
- [Mixed Partial](../../distributions/spaces-of-test-functions/mixed-partial.md)
- [Multi-index monomial](../integral-transforms/hausdorff-moment-problem/monomial-2.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](fourier-integral.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Partial derivatives are continuous linear operators on the Schwartz space](../../distributions/tempered-distributions/definitions-and-examples/differentiation-is-continuous-on-schwartz-space.md)

## Expansion

- Prove that $\int_{\mathbb R^n}e^{-ix\cdot\xi}\,\partial_jf(x)\,dx=i\xi_j\int_{\mathbb R^n}e^{-ix\cdot\xi}f(x)\,dx$ for every smooth $f:\mathbb R^n\to\mathbb C$ satisfying the Schwartz condition, every $\xi\in\mathbb R^n$ and every $j\in\{1,\ldots,n\}$ (Teschl, 2014, proof of Lemma 7.1, p. 188).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=199), §7.1, (7.1)–(7.3), printed p. 187 (notation, Schwartz condition and normalization), and Lemma 7.1, first identity of (7.4) and its proof, p. 188.
- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=15), World Scientific, 2001, §11.5, Definition 11.24, (11.18), and Proposition 11.25(b), (11.20), printed pp. 301–302.
