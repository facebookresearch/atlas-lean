# The free-decay inequality for a smooth field and its vector potential

Let $b>0$ and let $B:\mathbb R^3\to\mathbb R^3$ be a smooth field with $\nabla\cdot B=0$, with $J=\nabla\times B$ equal to $0$ for $|x|>b$, and with $B(x)\to0$ as $|x|\to\infty$. Let

$$
A(x)=\frac1{4\pi}\int_{\mathbb R^3}\frac{J(y)}{|x-y|}\,dy .
$$

1. $\nabla\times A=B$ and $\nabla\cdot A=0$. As $|x|\to\infty$, $A(x)=O(|x|^{-2})$ and the first derivatives of $A$ are $O(|x|^{-3})$; in particular $B(x)=O(|x|^{-3})$. For $r\ge b$ the mean of $A$ over the sphere $|x|=r$ is $0$.
2. $\displaystyle\int_{\mathbb R^3}|B|^2\,dx=\int_{\mathbb R^3}|\nabla A|^2\,dx=\int_{|x|<b}A\cdot J\,dx$, where $|\nabla A|^2$ is the sum of the squares of the nine first derivatives.
3. $\displaystyle\int_{\mathbb R^3}|B|^2\,dx\le\frac{b^2}{\pi^2}\int_{|x|<b}|\nabla\times B|^2\,dx$.

The [free-decay inequality for a conducting ball](magnetic-free-decay-poincare.md) is the statement 3 for fields that are only continuous across the surface of the ball.

## Depends on

- [Curl in three dimensions](../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-curl.md)
- [Spatial divergence](../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-divergence.md)

## Proof depends on

- [Biot–Savart law for velocity recovery from vorticity in three dimensions](../../../Physics/fluid-mechanics/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md), for $\nabla\times A=B$
- [Poisson equation for a compactly supported volume source](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/newtonian-potentials-of-volume-sources/poisson-equation-for-a-compactly-supported-volume-source.md), for $-\Delta A=J$
- [Newton's shell theorem](../../../Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md), for the means of $1/|x-y|$ and of $A$ over spheres
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md) and [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for the exchange of a spherical mean with the integral over $y$
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), to move derivatives of $A$ to $J$
- [Divergence theorem](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/divergence-theorem-on-a-bounded-domain-with-c1-boundary.md) and [Green's first identity](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md), on large balls
- [Poincaré inequality in a ball for functions with zero means on the outer spheres](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-in-a-ball-with-zero-means-on-outer-spheres.md), for the components of $A$
- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

Compare the third statement with the bound for the free decay of a magnetic field in the article of Backus cited below.

## Sources

- G. E. Backus, *A class of self-sustaining dissipative spherical dynamos*, Annals of Physics 4 (1958), 372–447 (not read; unverified): background, for the decay of the magnetic field of a conducting sphere in an insulator.
- The three statements and their proofs are derived here.
