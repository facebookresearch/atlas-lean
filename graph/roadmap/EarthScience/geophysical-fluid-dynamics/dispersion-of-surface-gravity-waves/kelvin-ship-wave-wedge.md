# Stationary phases in Kelvin's ship-wave pattern

Use linear gravity waves about rest in an inviscid, incompressible liquid of
constant density $\rho>0$ filling $z<0$. Assume irrotational motion, gravity of
magnitude $g>0$ directed downwards and no surface tension. Let $(x,y)\in\mathbb R^2$
be horizontal coordinates, $z$ height and $s\in\mathbb R$ time. A pressure point of
strength $P>0$ moves with velocity $(-U,0)$, $U>0$, reaching the origin at $s=0$.
Its excess pressure $p(\cdot,s)=P\delta_{(-Us,0)}$ acts on every smooth,
compactly supported test function $f$ of horizontal position by
$\langle p(\cdot,s),f\rangle=P f(-Us,0)$.

For the potential $\phi(x,y,z,s)$ with velocity $\nabla\phi$ (spatial gradient)
and elevation $\eta(x,y,s)$, use the forced problem

$$
\begin{aligned}
\phi_{xx}+\phi_{yy}+\phi_{zz}&=0 &&(z<0),\\
\nabla\phi&\longrightarrow 0 &&(z\to-\infty),\\
\eta_s&=\phi_z &&(z=0),\\
\phi_s+g\eta&=-p/\rho &&(z=0).
\end{aligned}
$$

Take $\phi$ spatially $C^2$ in the interior. Use distributional traces from below
for the surface conditions, interpreted in $(x,y,s)$. Off the track ($y\ne0$),
require $\eta$ to be $C^1$ in $(x,y,s)$ and $\phi$ jointly $C^1$ in $(x,y,z,s)$
up to $z=0$; there the conditions hold classically. Select the retarded wake,
steady relative to the pressure point: superpose responses to past pressure
impulses with no added free wave.

At $s=0$, for an observation point $(x,y)$ behind the source and off its track
($x>0$, $y\ne0$), the impulse at $s=-t$, $t>0$, came from $(Ut,0)$.
Use the following distance and far-field impulse phase in the stationary-phase model:

$$
r(t)=\sqrt{(Ut-x)^2+y^2},\qquad
\Phi(t)=\frac{gt^2}{4r(t)}+\frac{\pi}{2}.
$$

Let $\alpha=\arctan(|y|/x)$ be the angle from the trailing axis. The number of
distinct positive times solving $\Phi'(t)=0$ is

$$
\begin{cases}
2 & \alpha<\arcsin(1/3),\\
1 & \alpha=\arcsin(1/3),\\
0 & \alpha>\arcsin(1/3).
\end{cases}
$$

Thus the wedge of stationary phases has half-angle $\arcsin(1/3)$ regardless of $U$.

## Depends on

- [Delta distribution](../../../Analysis/distributions/tempered-distributions/definitions-and-examples/delta-distribution.md)
- [Action of a differential operator on distributions](../../../Analysis/distributions/distributional-derivatives/action-of-a-differential-operator-on-distributions.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Lamb (Art. 256, (12)–(16), p. 436)
identifies the two contributions inside the wedge with transverse and divergent
waves, calling the latter lateral waves. The approximation for their heights fails
where the two stationary points merge. Lamb restricts the impulse approximation
to large $gt^2/(4r(t))$ and cautions against applying it near the moving source
(Art. 256, final paragraph, p. 437).

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb),
  6th ed. (1932), Dover printing (1945), Art. 255, (1)–(8), pp. 429–430
  (linear equations and deep-water modes), (28)–(35), pp. 432–433 (impulse);
  Art. 256, opening construction and (1)–(3), pp. 433–434 (past impulses
  and phase), construction leading to (7), p. 435 (count and angle), and
  (8), p. 435 (pressure strength). Here $U=c$ and $r$ is Lamb's distance $QP$.
  We reverse Lamb's potential sign and retain the applied pressure in Art. 255
  (1). The delta notation and trace requirements specify our interpretation of
  point forcing; the count concerns the stated phase, not existence of a wake.
