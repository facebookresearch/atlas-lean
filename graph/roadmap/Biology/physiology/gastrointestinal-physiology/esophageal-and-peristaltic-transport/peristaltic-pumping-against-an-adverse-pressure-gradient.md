# Peristaltic pumping against rising pressure

A travelling constriction can carry fluid towards higher pressure. The load here is the net pressure increase
across one wavelength, not a pointwise sign condition on the gradient. For related models see the
[gastrointestinal reading guide](../gastrointestinal-physiology-reading-guide.md).

**Model.** Assume planar flow, a wavelength much greater than the channel height and a Reynolds number
small enough to neglect inertia. Take a Newtonian liquid with constant positive viscosity and density.
Use units in which the mean channel half-height, wave speed and
viscosity are one. The walls move only transversely. In laboratory coordinates $X$ (axial position) and $t$
(time), both real, the walls have ordinates $\pm h(s)$, where

$$s=k(X-t),\qquad h(s)=1-b\cos s,\qquad k>0,\quad 0\le b<1.$$

Here $s$ is the phase travelling with the wave, $k$ the wavenumber and $b$ the relative amplitude.
The theorem concerns the inertia-free lubrication equations below, for every $k>0$ in that reduced model.

On $0\le y\le h(s)$, let $u(s,y)$ be the steady axial velocity relative to the wave. Assume it is continuous,
$2\pi$-periodic in $s$ and twice continuously differentiable in $y$ up to the boundaries. Take pressure
$p\in C^1(\mathbb R)$ depending only on $s$, with periodic derivative of period $2\pi$. Choose pressure units
so that the axial balance, symmetry and no slip read

$$u_{yy}(s,y)=p'(s)\quad (0<y<h(s)),\qquad u_y(s,0)=0,\qquad u(s,h(s))=-1.$$

Measure flux per unit span through this half of the channel. Assume that $q=\int_0^{h(s)}u(s,y)\,dy$ is
independent of $s$. At any fixed $X$, define the mean laboratory flux over a cycle of duration $T=2\pi/k$ and
the downstream pressure rise $D$ by

$$\bar Q=\frac1T\int_0^T\int_0^{h(k(X-t))}\bigl[1+u(k(X-t),y)\bigr] \,dy\,dt,
\qquad D=\int_0^{2\pi}p'(s)\,ds.$$

**Pumping characteristic.** For every real wave-frame flux $q$ the relation is

$$\bar Q=1+q,\qquad D=-3\int_0^{2\pi}\frac{q+h(s)}{h(s)^3}\,ds.$$

The line in the $(\bar Q,D)$ plane meets the axes at $(0,D_0)$ (stall) and $(\bar Q_0,0)$ (no load).
For $0<b<1$ both $D_0$ and $\bar Q_0$ are positive. Net transport follows the wave against the adverse
mean gradient precisely on the open segment between these points:

$$\bar Q>0\ \text{and}\ D>0\quad\Longleftrightarrow\quad 0<\bar Q<\bar Q_0
\quad\Longleftrightarrow\quad 0<D<D_0.$$

At $b=0$ both intercepts vanish and the strict pumping interval is empty.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. Kalayeh, H. Xie, J. B. Fowlkes, B. S. Sack and W. W. Schultz,
  [*Longitudinal wall motion during peristalsis and its effect on reflux*](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/longitudinal-wall-motion-during-peristalsis-and-its-effect-on-reflux/DE1B421781A90AE0F3209E95DE1ED6EA),
  *J. Fluid Mech.* **964** (2023), A30, published version. Sections 2.1–2.2, pp. A30-3–6, (2.1)–(2.5) and
  (2.8)–(2.11) give the geometry, balance and flux convention. Section 2.3, pp. A30-6–7, (2.13)–(2.16)
  and the intercept discussion give the pump law and operating interval. Kalayeh et al. credit Shapiro,
  Jaffrin and Weinberg (1969) with the classical pressure–flux relation for $\beta=0$ (no axial wall motion) and the
  interpretation of the intercepts; see §2.1 after (2.4), §2.3 and figure 14, p. A30-20, which plots
  $D/(2\pi)$ vertically. For the amplitude dependence see §3, figure 11 and its discussion, pp. A30-16–17.
  Here the gap stays open and the integration variable in (2.14) is written as phase $s$, with pressure
  scaled to the phase derivative in the balance above.
