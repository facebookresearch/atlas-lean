# Boundary values and masses of the reflected kernels

For positive elapsed time $s$, each reflected kernel is symmetric in $x,y$ and satisfies the heat equation with diffusivity $k$ in the observation variable and time. At the left endpoint $G_D(0,y,s)=0$ whereas $\partial_xG_N(0,y,s)=0$. For $x,y\ge0$ with $x\ne y$, both kernels tend to zero as $s\downarrow0$.

Their masses obey distinct statements: for each fixed $x>0$, $\int_0^\infty G_D(x,y,s)\,dy\to1$ as $s\downarrow0$; for every fixed $y\ge0$ and every $s>0$, $\int_0^\infty G_N(x,y,s)\,dx=1$. The Dirichlet limit is an interior limit, not a statement at $x=0$.

## Depends on

- [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [The heat kernel solves the heat equation](../../heat-kernel-has-deriv-at-time-eq-laplaci.md): the whole-line kernel has unit diffusivity; use time $ks$ before translating and reflecting the space coordinate.
- [First spatial derivative of the heat kernel](../../one-dimensional-heat-kernel-derivatives-and-domi/heat-kernel-dx.md)
- [The heat kernel has total mass one](../../integral-heat-kernel.md)
- [Change of variables in the Lebesgue integral on the line](../../../../real-functions/integration/change-of-variables-on-an-interval.md): reflect one half of the whole-line Gaussian integral for the Neumann mass; for the Dirichlet limit the subtracted image has mass in a receding Gaussian tail after rescaling.
- [Gaussian integral](../../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): the rescaled image tail tends to zero for fixed $x>0$ because the Gaussian is integrable.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=117), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.4)–(3.2.10) and the intervening limits, p. 107.
