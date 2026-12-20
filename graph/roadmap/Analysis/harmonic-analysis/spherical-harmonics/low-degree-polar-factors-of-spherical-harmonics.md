# Low-degree polar factors of spherical harmonics

On the unit sphere in $\mathbb R^3$, let $\phi\in(0,\pi)$ be the polar angle and $m$ the integer azimuthal order. The polar equation for degree $\ell$ is

$$
\Phi''+\cot\phi\,\Phi'+\left(\ell(\ell+1)-\frac{m^2}{\sin^2\phi}\right)\Phi=0.
$$

Put $z=\cos\phi$ and $s=\sin\phi$. For each pair below, the solutions of the form $\Phi(\phi)=L(z,s)$, with $L$ a real polynomial of total degree at most $\ell$, are exactly the real multiples of the listed factor:

| Degree $\ell$ | Order $\lvert m\rvert$ | Polar factor |
|---|---|---|
| $0$ | $0$ | $1$ |
| $1$ | $0$ | $z$ |
| $1$ | $1$ | $s$ |
| $2$ | $0$ | $3z^2-1$ |
| $2$ | $1$ | $sz$ |
| $2$ | $2$ | $s^2$ |
| $3$ | $0$ | $5z^3-3z$ |

The first three degrees include all allowed integer orders; the degree-three entry concerns only the zonal mode $m=0$. These are polar factors, not normalized functions on the sphere. Opposite orders use the same polar equation.

## Proof depends on

- [Abel’s identity for solutions of a scalar linear equation](../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/abel-identity-for-scalar-solutions.md)
- [Testing independence of solutions at one point](../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/independence-of-solutions-from-one-wronskian.md)

## Expansion

A good expansion links:

- A page stating the separated polar equation for a mode $\Phi(\phi)e^{im\theta}$ of the negative round Laplacian $-\Delta_S$ on the unit sphere with eigenvalue $\ell(\ell+1)$ (Ivrii, §8.1, (8.1.7)–(8.1.9), printed p. 271).
- A page stating that each factor in the table is, up to a nonzero constant, $P_\ell^{\lvert m\rvert}(\cos\phi)$, with $P_\ell$ and $P_\ell^m$ as in Ivrii, §8.1, (8.1.10)–(8.1.13), printed p. 271, and solves the polar equation.
- A page stating that two solutions on $(0,\pi)$ of the same homogeneous equation $y''+\cot(\phi)y'+q(\phi)y=0$ with $q$ continuous on $(0,\pi)$, both bounded together with their first derivatives as $\phi\downarrow0$, are linearly dependent.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=288), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 8, for the setting and conventions used here: finding the polynomial polar factors in these seven cases is posed as an exercise in Problem 2(a)–(d), printed pp. 278–279, and the separated angular equations, allowed orders and associated Legendre functions appear in §8.1, (8.1.6)–(8.1.13), printed p. 271. The main result is derived here.
