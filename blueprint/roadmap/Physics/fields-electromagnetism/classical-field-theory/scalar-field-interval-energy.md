# Energy balance for a real scalar field on a finite interval

Let $a<b$, let $I$ be an open time interval, and fix $c>0$ and $\omega_0\in\mathbb R$. Let $\phi$ be a real $C^2$ field on an open neighborhood of $I\times[a,b]$. The first-order density and its Euler–Lagrange equation are

$$
\mathcal L=\tfrac12(\phi_t^2-c^2\phi_x^2-\omega_0^2\phi^2),\qquad
\phi_{tt}-c^2\phi_{xx}+\omega_0^2\phi=0.
$$

For every solution, its [time-translation current](time-translation-energy-current.md) satisfies

$$
e=\tfrac12(\phi_t^2+c^2\phi_x^2+\omega_0^2\phi^2),\qquad j=-c^2\phi_t\phi_x,\qquad \partial_t e+\partial_x j=0.
$$

In particular, for $E(t)=\int_a^b e(t,x)\,dx$ and every $t\in I$,

$$
E'(t)=j(t,a)-j(t,b).
$$

No boundary condition is assumed in the balance. Positive $j$ points to the right; the outward flux at the **left** end is $-j(t,a)$.

## Expansion

Statement prerequisites:

- [Energy current for time translations of a scalar field](time-translation-energy-current.md)

Proof prerequisites:

- [Energy current for time translations of a scalar field](time-translation-energy-current.md)
- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- David Tong, *Classical Field Theory*, [§1.1.1, Eqs. (1.10)–(1.15)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html#SS1.SSS1) (metric and scalar PDE); [§1.3.2, Eqs. (1.43)–(1.47)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html#SS3.SSS2) (scalar current and energy); [§1.3.1, Eqs. (1.34)–(1.35)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html#SS3.SSSx1) (finite-region flux). The interval and polynomial above specialize those formulas in one spatial dimension.
