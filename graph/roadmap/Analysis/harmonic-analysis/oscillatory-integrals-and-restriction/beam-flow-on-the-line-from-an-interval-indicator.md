# A bounded oscillatory integral for beam flow from an interval indicator

Consider $u_{tt}=-4u_{xxxx}$ on the real line for all real times, with initial displacement $g=\mathbf 1_{(-2,2)}$ and zero initial velocity. The Fourier solution is

$$u(x,t)=\frac{2}{\pi}\int_0^\infty\frac{\sin(2\xi)}{\xi}\cos(2t\xi^2)\cos(x\xi)\,d\xi,$$

where the frequency cutoff tends to infinity in $L^2$ in the spatial variable. This solution has a representative bounded uniformly in both $x$ and $t$. The displacement trace is taken in $L^2$ and the velocity trace in distributions; changing the initial values at the two endpoints has no effect on either trace.

## Depends on

- [Fourier integral at an inverse continuous character](../continuous-character-fourier-integrals/fourier-integral.md): use angular frequency with forward transform $\int e^{-ix\xi}g(x)\,dx$ and inverse factor $1/(2\pi)$.
- Solutions of $u_{tt}=-4u_{xxxx}$ in distributions on $\mathbb R^2$, the displacement trace in $L^2$ and the velocity trace in distributions at $t=0$ (plain text).

## Proof depends on

- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): on $L^1\cap L^2$ the $L^2$ transform agrees with the Fourier integral, and $\|\mathcal Ff\|_2^2=2\pi\|f\|_2^2$.
- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md): the $L^2$ Fourier transform preserves inner products.
- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../dispersive-equations-and-bourgain-spaces/free-schrodinger-propagator-dispersive-decay.md): the free Schrödinger group is a unitary, strongly continuous Fourier multiplier on $L^2$, with its kernel on Schwartz data.
- [Two far-field intensity coefficients recover a compactly supported Schrödinger datum on the line](../phase-retrieval/two-far-field-coefficients-determine-the-fourier-phase.md): for compactly supported $L^2$ data, the positive-time Schrödinger evolution has a continuous kernel representative.
- [Change of variables on an injective differentiable image](../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the Jacobian change-of-variables formula.
- [Van der Corput oscillatory integral lemma](van-der-corput-oscillatory-integral-lemma.md): the second-derivative estimate $c_2\lambda^{-1/2}$ for oscillatory integrals, uniform in the interval.
- [Fourier transform of mixed partial derivatives of a Schwartz function](../continuous-character-fourier-integrals/fourier-transform-of-schwartz-mixed-partials.md): the Fourier transform of a derivative of a Schwartz function.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): Fubini's theorem.
- [The interval integral of the product rule](../../real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md): integration by parts on an interval.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): dominated convergence.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=217), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The equation and the initial data, with a bounded solution sought in Fourier-integral form, are posed, without an answer, in the Problems to §5.3, Problem 5(a), printed p. 207. The main result is derived here.

## Expansion

- Check the equation, the initial data and the Fourier-integral form against Victor Ivrii, *Partial Differential Equations*, Problems to §5.3, Problem 5(a), p. 207.
