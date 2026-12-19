# A bounded oscillatory integral for beam flow from an interval indicator

Consider $u_{tt}=-4u_{xxxx}$ on the real line for all real times, with initial displacement $g=\mathbf 1_{(-2,2)}$ and zero initial velocity. The Fourier solution is

$$u(x,t)=\frac{2}{\pi}\int_0^\infty\frac{\sin(2\xi)}{\xi}\cos(2t\xi^2)\cos(x\xi)\,d\xi,$$

where the frequency cutoff tends to infinity in $L^2$ in the spatial variable. This solution has a representative bounded uniformly in both $x$ and $t$. The displacement trace is taken in $L^2$ and the velocity trace in distributions; changing the initial values at the two endpoints has no effect on either trace.

## Depends on

- [Fourier integral at an inverse continuous character](../continuous-character-fourier-integrals/fourier-integral.md): use angular frequency with forward transform $\int e^{-ix\xi}g(x)\,dx$ and inverse factor $1/(2\pi)$.

## Proof depends on

- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): the indicator belongs to $L^1\cap L^2$, and direct integration gives transform $2\sin(2\xi)/\xi$, with value $4$ at zero. The frequency equation is $v_{tt}=-4\xi^4 v$ with $v(0)=\widehat g$ and $v_t(0)=0$, so $v(t)=\cos(2t\xi^2)\widehat g$. Inverting the even transform yields the displayed cosine integral. The cutoff tails vanish in $L^2$ by Plancherel, and dominated convergence gives $u(t)\to g$ in $L^2$. Against Schwartz tests the rapidly decreasing frequency factor permits two time derivatives, gives $u_t(0)=0$, and verifies the PDE in distributions.
- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../dispersive-equations-and-bourgain-spaces/free-schrodinger-propagator-dispersive-decay.md): for $t\ne0$ the cosine multiplier is the real part on this real input of the free Schrödinger multiplier at time $2t$. Hence a representative is the real part of $(8\pi i t)^{-1/2}\int_{-2}^2 e^{i(x-y)^2/(8t)}\,dy$, with the principal square root. To use the kernel formula for this nonsmooth input, approximate the indicator by smooth compactly supported mollifications in both $L^1$ and $L^2$. For fixed nonzero time the integral converges uniformly by the $L^1$ kernel bound, and the unitary evolution converges in $L^2$, identifying the two limits almost everywhere.
- [Van der Corput oscillatory integral lemma](van-der-corput-oscillatory-integral-lemma.md): put $z=(x-y)/\sqrt{8|t|}$ in this last integral. Its modulus is $1/\sqrt\pi$ times the modulus of the integral of $e^{i\operatorname{sgn}(t)z^2}$ over an interval. The phase has second derivative of absolute value $2$, so the order-two estimate with parameter one gives a bound independent of both interval endpoints, hence independent of $x,t$. At time zero choose the prescribed indicator representative. A bound obtained only by taking absolute values before this rescaling would instead blow up as $t\to0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=217), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Solving the fourth-order wave equation for these data by a Fourier integral is posed as an exercise in the Problems to §5.3, Problem 5(a), printed p. 207. The free quadratic-phase kernel for either sign of time is (5.3.12), p. 199.
