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

## Work the example

Use physical coordinates $(t,x)$: $c$ has units length/time and $\omega_0$ inverse time, so all three terms in the field equation have units of field/time squared. Relative to coordinates $(ct,x)$ the metric is $\operatorname{diag}(1,-1)$ and the inverse-length parameter in the squared mass term is $|\omega_0|/c$. All energy quantities use the normalization of the displayed density.

1. **Vary the three slots.** Their derivatives are $\mathcal L_\phi=-\omega_0^2\phi$, $\mathcal L_{\phi_t}=\phi_t$ and $\mathcal L_{\phi_x}=-c^2\phi_x$. Inserting them in $\partial_t\mathcal L_{\phi_t}+\partial_x\mathcal L_{\phi_x}-\mathcal L_\phi=0$ gives the stated PDE. In particular, the negative potential term in the density gives a **positive** restoring term in the PDE.
2. **Check local conservation directly.** Differentiating $e$ gives $\phi_t\phi_{tt}+c^2\phi_x\partial_t\phi_x+\omega_0^2\phi\phi_t$. Differentiating $j$ gives $-c^2(\partial_x\phi_t)\phi_x-c^2\phi_t\phi_{xx}$. The mixed terms cancel because $\phi$ is $C^2$. Their sum is $\phi_t(\phi_{tt}-c^2\phi_{xx}+\omega_0^2\phi)$, zero on solutions.
3. **Keep the boundary.** The integrand is $C^1$ on each compact subrectangle, so $E'(t)=\int_a^b\partial_t e\,dx=-\int_a^b\partial_x j\,dx=j(t,a)-j(t,b)$. Integrating in time from $s$ to $t$ gives the actual energy change as the time integral of incoming minus outgoing flux.

## Reflecting ends or an open window?

If the endpoint values $\phi(t,a)$ and $\phi(t,b)$ are each constant in time, $\phi_t=0$ at both ends. Then $j(t,a)=j(t,b)=0$ and $E$ is constant. Merely fixing the *variations* there while deriving the PDE need not give constant energy: the prescribed values could themselves change in time. More generally, equal endpoint currents suffice, even when neither is zero.

For a contrasting calculation choose dimensionless coordinates with $c=1$, set $\omega_0=0$, and take the open observation window $[0,1]$ cut out of the whole line. The right-moving profile $\phi(t,x)=(x-t)^2/2$ solves the wave equation: $\phi_{tt}=\phi_{xx}=1$. Here $e=j=(x-t)^2$, so

$$
E(t)=t^2-t+\tfrac13,\qquad j(t,0)=t^2,\qquad j(t,1)=(1-t)^2.
$$

At $t=0$ no energy enters on the left and one unit per unit time leaves on the right: $E'(0)=-1$. Over $0\le t\le 1/2$ the interval energy falls from $1/3$ to $1/12$. Nothing is destroyed locally. This polynomial need not have finite energy on the whole line; the calculation only uses a finite interval.

## Depends on

- [Energy current for time translations of a scalar field](time-translation-energy-current.md)

## Proof depends on

- [Energy current for time translations of a scalar field](time-translation-energy-current.md)
- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- David Tong, *Classical Field Theory*, [§1.1.1, Eqs. (1.10)–(1.15)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html#SS1.SSS1) (metric and scalar PDE); [§1.3.2, Eqs. (1.43)–(1.47)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html#SS3.SSS2) (scalar current and energy); [§1.3.1, Eqs. (1.34)–(1.35)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html#SS3.SSSx1) (finite-region flux). The interval and polynomial above specialize those formulas in one spatial dimension.
