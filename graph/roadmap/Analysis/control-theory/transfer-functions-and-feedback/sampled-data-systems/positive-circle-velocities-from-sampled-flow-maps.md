# Positive circle velocities from sampled flow maps

Suppose the entire **forward characteristic map** at time one is observed for a putative autonomous transport equation $u_t+v(x)u_x=0$ on $\mathbb T=\mathbb R/\mathbb Z$. The velocity sought is continuous, periodic and strictly positive. The datum $F$ is an orientation-preserving $C^1$ circle diffeomorphism, specified modulo whole turns, not a chosen displacement on the line. Define

$$D(F)=\sup_{n\in\mathbb Z,\ x\in\mathbb T}(F^n)'(x).$$

The derivative is that of any increasing lift; the zero iterate contributes one. Call $F$ realizable if it is the time-one map $x(0)\mapsto x(1)$ of the characteristic equation $\dot x=v(x)$ for some such velocity $v$. Then $F$ is realizable **if and only if** $D(F)<\infty$. When finite, this number is the exact **minimum** of $\max v/\min v$ over all realizing velocities. One optimally proportioned speed profile, before choosing its overall scale, is

$$V(x)=\sup_{n\in\mathbb Z}\frac{1}{(F^n)'(x)}.$$

In particular this supremum is continuous, although no equicontinuity of the derivatives is assumed.

Here are all the speeds. Normalize $\rho_0=V^{-1}/\int_0^1 V^{-1}$, put $H_0(x)=\int_0^x\rho_0(s)ds$ on the real line and let $\alpha\in[0,1)$ be the angle of $F$ in this coordinate: $H_0 F H_0^{-1}=R_\alpha$ on the circle, where $R_\alpha(y)=y+\alpha\bmod1$. Then

$$v(x)=\frac{\omega}{\rho_0(x)g(H_0(x))},\qquad \omega=\alpha+k>0,\quad k\in\mathbb Z.$$

Here $g$ is any positive continuous one-periodic function of mean one satisfying $g(y+\alpha)=g(y)$. For irrational $\alpha$, only $g=1$ is possible. For $\alpha=p/q$ in lowest terms $g$ is arbitrary of period $1/q$ and mean one. In particular a realizable map with a fixed point must be the identity. For the identity, any positive continuous velocity shape is allowed, scaled to make its number of turns per unit time, $1/\int_0^1v^{-1}$, a positive integer.

**Second observation.** Let $F,G$ be the observed maps at times $1,\tau$ respectively, where $\tau>0$ is irrational and both maps are orientation-preserving $C^1$ diffeomorphisms. They come from the same strictly positive autonomous velocity exactly under the following test:

1. At least one map $J$ passes the bounded-iterate test and has irrational rotation angle.
2. $F$ and $G$ commute. In the normalized coordinate $H_J$ constructed above from $J$, both maps are then rotations; denote the respective angles by $\alpha,\beta$ modulo one.
3. There is a positive real $\omega$ with $\omega\equiv\alpha\pmod1$ and $\tau\omega\equiv\beta\pmod1$.

There is at most one such $\omega$, and in this case the velocity itself is unique: $v(x)=\omega/H_J'(x)$. This is an exact compatibility test for whole maps, not a noise stability estimate or an inference from two point trajectories.

## Depends on

- [Rotation number of a lift](../../../../Dynamics/low-dimensional-dynamics/linearization-of-circle-diffeomorphisms/has-rotation-number.md)
- [Periodic orbits in circle order](../../../../Dynamics/low-dimensional-dynamics/circle-homeomorphisms/periodic-orbits-in-circle-order.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Fibres of the irrational rotation coordinate](../../../../Dynamics/low-dimensional-dynamics/circle-homeomorphisms/irrational-rotation-fibres.md)

## Related topics

- [Denjoy distortion and wandering intervals](../../../../Dynamics/low-dimensional-dynamics/linearization-of-circle-diffeomorphisms/denjoy-distortion.md)

## Expansion

A good expansion links:

- a page for the characteristic flow of $\dot x=v(x)$ for a positive periodic velocity on the circle and its straightening coordinate, from the transport equation and its characteristics (Ivrii, §2.1.1, (2.1.1)–(2.1.2), for these), using the [fundamental theorem of calculus](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md);
- a page showing that a lift conjugated to a translation by $b$ has [rotation number](../../../../Dynamics/low-dimensional-dynamics/linearization-of-circle-diffeomorphisms/has-rotation-number.md) $b$;
- a page showing that a realizable map has all iterate derivatives bounded, with the two-sided bounds and the profile $V$;
- a page for a bi-Lipschitz coordinate conjugating a map with bounded iterate derivatives to a rotation, by averaging iterates and the Arzelà–Ascoli theorem, so that the map is periodic for a rational angle (compare [periodic orbits in circle order](../../../../Dynamics/low-dimensional-dynamics/circle-homeomorphisms/periodic-orbits-in-circle-order.md)) and has dense orbits for an irrational one;
- a page showing that $V$ is continuous;
- a page for the normalized coordinate $H_0$ and the description of all realizing velocities;
- a page for the realizability criterion and the minimal ratio $\max v/\min v=D(F)$;
- a page for the continuous functions invariant under the rotation by $\alpha$, and the consequences for fixed points and the identity;
- a page showing that a homeomorphism commuting with an irrational rotation is a rotation, using the [fibres of the irrational rotation coordinate](../../../../Dynamics/low-dimensional-dynamics/circle-homeomorphisms/irrational-rotation-fibres.md);
- a page for the two-map compatibility test and the uniqueness of the velocity.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=37), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.1, (2.1.1)–(2.1.2), printed p. 27, for the transport equation and the ODE of its characteristics. The main result is derived here.
