# A distribution with one zero partial derivative factors through coordinate integration

Let $T$ be a distribution on $\mathbb R^n$ for $n\ge1$: a continuous complex-linear functional on smooth compactly supported tests in the usual test-function topology. A sequence of tests tends to zero precisely when one compact set contains their supports and every derivative tends uniformly to zero there. Write $x=(y,z)$, where $z$ is the chosen coordinate. Suppose $\partial_zT=0$, meaning $\langle T,\partial_z\varphi\rangle=0$ for every test $\varphi$. Then there is a distribution $S$ on $\mathbb R^{n-1}$ such that

$$
 \langle T,\varphi\rangle=\langle S,A_\varphi\rangle,\qquad
 A_\varphi(y)=\int_{\mathbb R}\varphi(y,z)\,dz.
$$

Here $A_\varphi$ is a smooth compactly supported test in the remaining variables. In dimension one the formula reads $\langle T,\varphi\rangle=c\int_{\mathbb R}\varphi(z)\,dz$ for some $c\in\mathbb C$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Test function on an open set](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): the real and imaginary parts of a complex test are smooth and compactly supported.
- [Mixed Partial](../../spaces-of-test-functions/mixed-partial.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md)

## Proof depends on

- [Compactly supported primitive after subtracting the coordinate integral](compactly-supported-primitive-of-a-corrected-test-function.md)
- [Standard Friedrichs mollifier on Euclidean space](../../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): choose a one-dimensional smooth test $\theta$ of integral one.
- [Convergence of test functions](../../spaces-of-test-functions/convergence-of-test-functions.md): fixed compact support and uniform convergence of all derivatives give continuity on test sequences for $\psi(y)\mapsto\psi(y)\theta(z)$.
- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): derivatives of this product in the separated variables are products of the corresponding derivatives.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=744), UC San Diego lecture notes, June 9, 2003, §34.2, Lemma 34.15 and proof, pp. 730–731; the one-dimensional conclusion is also used in the proof of Corollary 34.16, p. 731; Definitions 34.1–34.2, p. 725, and 34.8, p. 728.
