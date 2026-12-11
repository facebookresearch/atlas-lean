# Joint real analyticity of heat evolution for square-integrable data

Let $n\ge1$ and let $f\in L^2(\mathbb R^n,dx)$ be complex-valued. For $t>0$ and $x\in\mathbb R^n$ define

$$
u(t,x)=\int_{\mathbb R^n}(2\pi t)^{-n/2}
       \exp\!\left(-\frac{|x-y|^2}{2t}\right) f(y)\,dy.
$$

The map $u$ is smooth and real analytic jointly in $(t,x)$ on $(0,\infty)\times\mathbb R^n$: near each point there it is represented by a convergent power series in the real time and space coordinates.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fundamental solution of the heat equation](../heat-kernel.md): Driver’s kernel is this one at time $t/2$.
- [Heat convolution](../heat-convolution.md): the displayed integral uses the same convolution formula with complex-valued data.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smooth order and analytic order in the real variables.

## Proof depends on

- [Holomorphic extension of the Euclidean heat kernel](holomorphic-extension-of-the-euclidean-heat-kernel.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Holomorphic maps of several complex variables are analytic](../../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md)

## Expansion

Attach the local integrable bounds for differentiating the continued Gaussian against square-integrable data, the step left to the reader in Driver’s proof of Proposition 45.2(1), p. 950.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=172), UC San Diego lecture notes, June 9, 2003, Chapter 45, Proposition 45.2(1) and the first paragraph of its proof, printed p. 950; equation (45.3), printed p. 949.

## Related topics

- [The heat convolution is smooth at positive time](../heat-convolution-smooth.md): bounded measurable real data and smoothness, not analyticity.
