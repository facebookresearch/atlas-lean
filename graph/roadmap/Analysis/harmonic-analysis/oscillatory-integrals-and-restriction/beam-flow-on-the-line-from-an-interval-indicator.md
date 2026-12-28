# A bounded oscillatory integral for beam flow from an interval indicator

Consider $u_{tt}=-4u_{xxxx}$ on the real line for all real times, with initial displacement $g=\mathbf 1_{(-2,2)}$ and zero initial velocity. The Fourier solution is

$$u(x,t)=\frac{2}{\pi}\int_0^\infty\frac{\sin(2\xi)}{\xi}\cos(2t\xi^2)\cos(x\xi)\,d\xi,$$

where the frequency cutoff tends to infinity in $L^2$ in the spatial variable. This solution has a representative bounded uniformly in both $x$ and $t$. The displacement trace is taken in $L^2$ and the velocity trace in distributions; changing the initial values at the two endpoints has no effect on either trace.

## Depends on

- [Fourier integral at an inverse continuous character](../continuous-character-fourier-integrals/fourier-integral.md): use angular frequency with forward transform $\int e^{-ix\xi}g(x)\,dx$ and inverse factor $1/(2\pi)$.

## Proof depends on

- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): the $L^2$ transform of the indicator is its Fourier integral.
- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../dispersive-equations-and-bourgain-spaces/free-schrodinger-propagator-dispersive-decay.md): the oscillatory kernel of the free Schrödinger propagator.
- [Van der Corput oscillatory integral lemma](van-der-corput-oscillatory-integral-lemma.md): oscillatory integrals with a quadratic phase are bounded independently of the interval.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=217), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The equation and the initial data, with a bounded solution sought in Fourier-integral form, are posed, without an answer, in the Problems to §5.3, Problem 5(a), printed p. 207. The main result is derived here.

## Expansion

A good expansion links:

- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md), restated in the angular-frequency convention used here.
- The Fourier transform of the $j$th derivative of a Schwartz function is $(i\xi)^j$ times its Fourier transform.
- The kernel formula of the free Schrödinger propagator for the indicator of a bounded interval, extending the Schwartz-input formula of the linked propagator page.
- The uniform bound $\bigl|\int_\alpha^\beta e^{\pm iz^2}\,dz\bigr|\le5$ for all real $\alpha<\beta$.
- Pages for the definitions of a solution of $u_{tt}=-4u_{xxxx}$ in distributions on $\mathbb R^2$ and of its displacement trace in $L^2$ and velocity trace in distributions at time zero.
