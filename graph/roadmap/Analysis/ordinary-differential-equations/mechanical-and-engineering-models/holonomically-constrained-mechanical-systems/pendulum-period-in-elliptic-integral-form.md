# The pendulum period as a complete elliptic integral

Consider a frictionless pendulum of length $L>0$ under constant gravitational acceleration $g>0$. Let $T(a)$ be the duration of a full oscillation after release from rest at an angle $0<a<\pi$ in radians from the downward vertical. With $k=\sin(a/2)$, the period is

$$
T(a)=4\sqrt{\frac{L}{g}}\,K(k),
\qquad
K(k)=\int_0^{\pi/2}\frac{d\varphi}{\sqrt{1-k^2\sin^2\varphi}}.
$$

Here $k$ is the modulus of the complete elliptic integral of the first kind.

## Depends on

- [Oscillation period of a pendulum released from rest](oscillation-period-of-a-pendulum-released-from-rest.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Period integral for the nonlinear pendulum](period-integral-for-the-nonlinear-pendulum.md) gives the integral in the angle of the pendulum.
- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md) with $\sin(u/2)=k\sin\varphi$ for the angle $u$.
- [Improper Riemann integral at a finite singularity](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/improper-riemann-integral-at-a-finite-singularity.md) for the limit at the turning point.

## Sources

- C. G. Carvalhaes and P. Suppes, [*Approximations for the period of the simple pendulum based on the arithmetic-geometric mean*](https://suppescorpus.stanford.edu/sites/g/files/sbiybj32751/files/media/file/approximations_for_the_period_of_the_simple_pendulum_based_on_the_arithmetic-geometric_mean_431.pdf), American Journal of Physics 76 (2008), §II, pp. 1150–1151, equations (2)–(4).
