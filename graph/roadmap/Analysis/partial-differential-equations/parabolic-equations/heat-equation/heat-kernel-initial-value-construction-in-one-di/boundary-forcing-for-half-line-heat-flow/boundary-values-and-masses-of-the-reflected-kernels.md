# Boundary values and masses of the reflected kernels

For positive elapsed time $s$, each reflected kernel is symmetric in $x,y$ and satisfies the heat equation with diffusivity $k$ in the observation variable and time. At the left endpoint $G_D(0,y,s)=0$ whereas $\partial_xG_N(0,y,s)=0$. For $x,y\ge0$ with $x\ne y$, both kernels tend to zero as $s\downarrow0$.

Their masses obey distinct statements: for each fixed $x>0$, $\int_0^\infty G_D(x,y,s)\,dy\to1$ as $s\downarrow0$; for every fixed $y\ge0$ and every $s>0$, $\int_0^\infty G_N(x,y,s)\,dx=1$. The Dirichlet limit is an interior limit, not a statement at $x=0$.

## Depends on

- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Heat data at the left end of a half-line](heat-data-at-the-left-end-of-a-half-line.md)
- [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md)
- [Lebesgue integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [The heat kernel solves the heat equation](../../heat-kernel-has-deriv-at-time-eq-laplaci.md): the whole-line kernel has unit diffusivity; use time $ks$ before translating and reflecting the space coordinate.
- [First spatial derivative of the heat kernel](../../one-dimensional-heat-kernel-derivatives-and-domi/heat-kernel-dx.md)
- [Second spatial derivative of the one-dimensional heat kernel](../../one-dimensional-heat-kernel-derivatives-and-domi/has-deriv-at-heat-kernel-dx-space.md)
- [Decay of a polynomial divided by the exponential at $+\infty$](../../../../../asymptotic-analysis/growth-rates-and-asymptotic-scales/polynomial-growth-is-slower-than-exponential-gro/a-polynomial-divided-by-the-exponential-tends-to.md)
- [Integrability of the heat kernel on the line](../../integrable-heat-kernel.md)
- [Additivity of the integral of integrable functions](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Invariance of the integral under $z\mapsto a-z$](../../../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/integral-sub-left-eq-self.md)
- [The heat kernel has total mass one](../../integral-heat-kernel.md)
- [Initial limits of the Gaussian primitive at positive and negative positions](../heat-flow-from-translated-step-profiles/gaussian-primitive-for-a-step-on-the-line.md)

## Expansion

Attach proofs of the reflected mass identities and symmetry asked for in Exercise 3.2.1(a,b), p. 107.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=117), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.4)–(3.2.10) and the intervening limits, p. 107. Equations (3.2.8)–(3.2.10) state the two mass properties and symmetry; their proofs are posed as Exercise 3.2.1(a,b), not worked here.
