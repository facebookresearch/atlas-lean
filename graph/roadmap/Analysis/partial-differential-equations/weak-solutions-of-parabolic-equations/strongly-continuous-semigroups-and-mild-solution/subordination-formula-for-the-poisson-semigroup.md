# Heat semigroup representation of the Poisson semigroup

Let $A$ be a nonpositive self-adjoint operator on a complex Hilbert space $H$. Write $T(r)=e^{rA}$ for $r\ge0$, and let $B=\sqrt{-A}$ be the nonnegative self-adjoint square root furnished by the spectral calculus. For $t\ge0$, the Poisson semigroup $e^{-tB}$ is given by the following identity on every vector $v\in H$:

$$
e^{-tB}v=\int_0^\infty\frac{e^{-s/2}}{\sqrt{2\pi s}}\,
             T\!\left(\frac{t^2}{2s}\right)v\,ds.
$$

The integral is taken in $H$.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Heat evolution for a nonpositive self-adjoint operator](spectral-heat-evolution.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

- [Non-equilibrium steady-state Laplace density of Brownian motion with resetting](../../../../Probability/stochastic-processes/stochastic-resetting-and-active-particles/brownian-resetting-capstone/brownian-resetting-ness-laplace-density.md): the scalar Gaussian integral, obtained from the displayed density with $D=r=1/2$ and $x_0=0$. Cited passage: Driver, §47.6.2, (47.10), printed p. 986.
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md)
- [Scalar coefficient identity of the spectral integral](../../../not-yet-classified/integral/inner-spectral-integral-apply.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)

## Expansion

Attach the composition rule for the spectral calculus of a possibly unbounded self-adjoint operator needed for the square-root substitution. Cited passage: Driver, §47.6.2, immediately after (47.10), printed p. 986.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, Chapter 47, §47.6.2, printed p. 986: equation (47.10) and the identity immediately following it.
