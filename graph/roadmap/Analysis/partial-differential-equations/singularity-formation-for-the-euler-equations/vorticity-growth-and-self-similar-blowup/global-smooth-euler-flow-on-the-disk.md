# Global smooth Euler flow on the disk

Let $D=\{(x_1,x_2)\in\mathbb R^2:x_1^2+(x_2-1)^2\le 1\}$. Use the velocity and boundary
conventions of the [disk setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md), but allow
any smooth real initial vorticity $\omega_0$ on $D$, with no sign or symmetry restriction.

For every such $\omega_0$ there exists a unique real vorticity $\omega$ on
$D\times[0,\infty)$, smooth up to the boundary on every $D\times[0,T]$ with $T>0$,
that satisfies

$$
\partial_t\omega+u\cdot\nabla\omega=0,\qquad \omega(\cdot,0)=\omega_0.
$$

Here $u=(\partial_{x_2}\psi,-\partial_{x_1}\psi)$, where at each time the stream function
solves $\Delta\psi=\omega$ in the interior of $D$ and $\psi=0$ on $\partial D$.
Thus the velocity has zero normal component on the boundary.

For the reflection $R(x_1,x_2)=(-x_1,x_2)$, the symmetry required in the disk construction
is that if $\omega_0(Rx)=-\omega_0(x)$ on $D$, then
$\omega(Rx,t)=-\omega(x,t)$ for all $x\in D$ and $t\ge 0$.

## Depends on

- [Odd-symmetric disk Euler setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md)
- [Continuous derivatives up to the boundary](../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md)

## Proof depends on

- [Green's function and Poisson kernel of a ball](../../../potential-theory/green-s-identities-and-green-s-functions/green-and-poisson-kernels-of-a-ball.md), for invariance of the disk Green function under simultaneous reflection of its arguments.

## Expansion

- Check the source for the precise smoothness at the boundary and at the initial time, and for global existence and uniqueness with this velocity convention.
- Local existence and uniqueness for smooth disk data and continuation with smoothness up to the boundary on every finite time interval.

## Sources

- T. Kato, *On classical solutions of the two-dimensional non-stationary Euler equation*, Archive for Rational Mechanics and Analysis **25** (1967), 188–200 (not read; unverified).
- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Annals of Mathematics **180** (2014), 1205–1220, §3, p. 1210, for odd symmetry (not read; unverified).
