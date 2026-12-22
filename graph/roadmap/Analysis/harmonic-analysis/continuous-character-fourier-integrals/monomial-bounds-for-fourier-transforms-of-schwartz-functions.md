# Monomial bounds for the Fourier transform of a Schwartz function

Suppose $f:\mathbb R^n\to\mathbb C$ is smooth and $x^\beta\partial^\gamma f(x)$ is bounded in $x$ for all multi-indices $\beta,\gamma\in\mathbb N_0^n$. This is the Schwartz condition; $x^\beta=\prod_{j=1}^n x_j^{\beta_j}$ and $\partial^\gamma$ denotes the corresponding mixed partial derivative. With Lebesgue measure put

$$
\widehat f(\xi)=(2\pi)^{-n/2}\int_{\mathbb R^n}f(x)e^{-ix\cdot\xi}\,dx.
$$

Multiplying the transform by any coordinate monomial leaves it bounded: for every $\alpha\in\mathbb N_0^n$,

$$
\sup_{\xi\in\mathbb R^n}\left|\xi^\alpha\widehat f(\xi)\right|<\infty.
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

- [Fourier transform of mixed partial derivatives of a Schwartz function](fourier-transform-of-schwartz-mixed-partials.md)
- [L¹ integral upper bound of a character Fourier value](norm-fourier-integral-le-integral-norm.md)
- [Partial derivatives are continuous linear operators on the Schwartz space](../../distributions/tempered-distributions/definitions-and-examples/differentiation-is-continuous-on-schwartz-space.md)

## Expansion

- Prove that every continuous $g:\mathbb R^n\to\mathbb C$ satisfies $\int_{\mathbb R^n}|g(x)|\,dx\le\Bigl(\sup_{x\in\mathbb R^n}(1+|x|^2)^{n/2+1}|g(x)|\Bigr)\int_{\mathbb R^n}(1+|x|^2)^{-(n/2+1)}\,dx$ (Hunter and Nachtergaele, 2001, proof of Proposition 11.25, p. 302).
- Prove that $\int_{\mathbb R^n}(1+|x|^2)^{-(n/2+1)}\,dx<\infty$ (stated without proof in Hunter and Nachtergaele, 2001, proof of Proposition 11.25, p. 302).
- Prove that $(1+|x|^2)^{n/2+1}|g(x)|$ is bounded on $\mathbb R^n$ for every smooth $g$ satisfying the Schwartz condition (used without proof in Hunter and Nachtergaele, 2001, proof of Proposition 11.25, p. 302).

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=15), World Scientific, 2001, §11.5, Definition 11.24, (11.18), and the boundedness assertion of Proposition 11.25(b), printed p. 301; proof on p. 302. The Schwartz condition is §11.1, Definition 11.1 and (11.3), p. 288.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=199), §7.1, (7.1)–(7.3) and the text between (7.2) and (7.3), printed p. 187; the weighted bound in the last paragraph of the proof of Lemma 7.1, p. 188.
