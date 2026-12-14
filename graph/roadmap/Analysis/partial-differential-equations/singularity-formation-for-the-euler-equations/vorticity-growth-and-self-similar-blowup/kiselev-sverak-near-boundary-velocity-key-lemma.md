# Kiselev–Šverák near-boundary velocity Key Lemma

**Lemma.** Fix an odd-symmetric disk Euler solution in the [disk setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md). For $x=(x_1,x_2)\in D^+$ define

$$
Q(x_1,x_2)=D^+\cap\{y:y_1\ge x_1,\ y_2\ge x_2\},\qquad
\Omega(x_1,x_2,t)=\frac{4}{\pi}
\int_{Q(x_1,x_2)}\frac{y_1y_2}{|y|^4}\omega(y,t)\,dy.
$$

Let $0<\gamma<\pi/2$. For nonzero points let $\phi$ be the usual polar angle about the origin. Let $D_1^\gamma$ be the intersection of $D^+$ with the sector $0\le\phi\le\pi/2-\gamma$, and let $D_2^\gamma$ be its intersection with $\gamma\le\phi\le\pi/2$.

There are $\delta>0$ and $C(\gamma)>0$ such that, for every $t\ge 0$,

$$
u_1(x_1,x_2,t)=-x_1\Omega(x_1,x_2,t)+x_1B_1(x_1,x_2,t),
\qquad x\in D_1^\gamma,\quad 0<|x|\le\delta,
$$

and

$$
u_2(x_1,x_2,t)=x_2\Omega(x_1,x_2,t)+x_2B_2(x_1,x_2,t),
\qquad x\in D_2^\gamma,\quad 0<|x|\le\delta,
$$

where the respective error functions satisfy

$$
|B_i(x_1,x_2,t)|\le C(\gamma)
\|\omega_0\|_{L^\infty(D^\circ)},\qquad i=1,2,
$$

on their stated domains.

## Depends on

- [Odd-symmetric disk Euler setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md)
- [Odd-symmetric half-disk Biot–Savart law](kiselev-sverak-half-disk-biot-savart-law.md)
- [Vorticity](../vorticity.md)
- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [Biot–Savart law recovering velocity from vorticity](../../../../Physics/fluid-mechanics/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md)

## Proof depends on

- [Odd-symmetric half-disk Biot–Savart law](kiselev-sverak-half-disk-biot-savart-law.md)
- [Dirichlet Green's function from a harmonic correction](../../../potential-theory/green-s-identities-and-green-s-functions/dirichlet-green-function.md)
- [Green's function and Poisson kernel of a ball](../../../potential-theory/green-s-identities-and-green-s-functions/green-and-poisson-kernels-of-a-ball.md)
- Kiselev–Šverák, Section 3, proof of Lemma 3.1: scaling to $D_R=RD$, local elliptic or direct estimate, logarithmic Green-function expansion, and tail estimates.

## Expansion

Expand the Section 3 scaling argument with the horizontal coordinate normalized to $x_1=1$; the estimate over the local ball by elliptic regularity or direct calculation; the Green-function expansion outside that ball using the inversion identities; and the integrals of the remainder and tail terms. Establish uniform convergence and integrability of the remainder and nonlocal kernels on the stated near-origin sectors. Put any externally cited elliptic result used by the proof on a result page before declaring this lemma ready.

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 3, Lemma 3.1, the two component velocity estimates, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
