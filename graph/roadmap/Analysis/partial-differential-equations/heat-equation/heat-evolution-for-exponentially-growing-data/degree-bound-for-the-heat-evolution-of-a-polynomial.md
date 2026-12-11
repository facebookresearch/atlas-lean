# Gaussian heat evolution does not increase polynomial degree

Let $d\ge1$, let $D\ge0$ be an integer, and let $q$ be a real polynomial on $\mathbb R^d$ of total degree at most $D$. Thus $q$ is a finite linear combination of monomials $y^\alpha$ with $\alpha_1+\cdots+\alpha_d\le D$. For each $t>0$, the function

$$
x\longmapsto \int_{\mathbb R^d} (2\pi t)^{-d/2}
          e^{-|x-y|^2/(2t)}q(y)\,dy
$$

is a polynomial in $x$ of total degree at most $D$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Multi-index monomial](../../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/monomial-2.md)
- [Fundamental solution of the heat equation](../heat-kernel.md): take time $t/2$ in the kernel for $\partial_t u=\Delta u$.
- [Heat convolution](../heat-convolution.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Total Degree aeval X add C](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/total-degree-aeval-x-add-c.md)
- [Absolute moments of a centered Gaussian are integrable](../../../../Probability/stochastic-calculus/construction-and-sample-paths-of-brownian-motion/integrable-abs-rpow-gaussian-real.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, §45.1, proof of Lemma 45.7, printed p. 954 (expansion of the translated polynomial and the resulting degree bound); equation (45.3), printed p. 949 (kernel normalization).
