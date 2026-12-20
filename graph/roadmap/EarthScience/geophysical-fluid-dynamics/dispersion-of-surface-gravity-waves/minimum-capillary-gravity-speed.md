# Minimum phase speed of deep-water capillary–gravity waves

Consider an inviscid, incompressible liquid of constant density $\rho>0$ in
irrotational motion. Linearise about rest in $z<0$ under downward gravity of
magnitude $g>0$, constant external pressure and surface tension $\gamma>0$.
Write $x\in\mathbb R$ for horizontal position, $z$ for height and $t\in\mathbb R$
for time. Require the potential $\phi$ and elevation $\eta$ to satisfy

$$
\begin{aligned}
\phi_{xx}+\phi_{zz}&=0 &&(z<0),\\
(\phi_x,\phi_z)&\longrightarrow(0,0) &&(z\to-\infty),\\
\eta_t&=\phi_z &&(z=0),\\
\phi_t+g\eta-\frac{\gamma}{\rho}\eta_{xx}&=0 &&(z=0).
\end{aligned}
$$

For each wavenumber $k>0$, consider a travelling mode smooth up to $z=0$,
with positive angular frequency $\omega(k)$ and amplitudes $a,b\in\mathbb R$,
$a\ne0$. Suppose it solves these equations with $\theta=kx-\omega(k)t$ and

$$
\eta(x,t)=a\cos\theta,\qquad \phi(x,z,t)=b e^{kz}\sin\theta.
$$

Then the phase speed is

$$
c(k)=\frac{\omega(k)}{k}=\sqrt{\frac{g}{k}+\frac{\gamma k}{\rho}}.
$$

With $\ell_c=\sqrt{\gamma/(\rho g)}$ the capillary length, the minimum occurs
at $k=1/\ell_c$ and has value

$$
\min_{k>0}c(k)=\left(\frac{4g\gamma}{\rho}\right)^{1/4}.
$$

## Depends on

- [Capillary length and finite-depth dispersion](capillary-gravity-dispersion.md)
- [Phase and group velocities](../../../Physics/waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md)

## Proof depends on

None.

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb),
  6th ed. (1932), Dover printing (1945), Art. 266, (1)–(5), pp. 456–457
  (depth dependence, kinematic condition and pressure jump), (14), p. 457
  (travelling profile), and the free-surface specialisation on p. 458;
  Art. 267, (1)–(7), pp. 458–459 (gravity, phase speed and minimum).
  Take the upper density $\rho'=0$, reverse the potential sign for velocity
  $\nabla\phi$, write $\gamma$ for $T_1$ and express (6) in wavenumbers.
- J. W. M. Bush, [*Water waves*](https://ocw.mit.edu/courses/18-357-interfacial-phenomena-fall-2010/229785489c81648500f89044a97c0e51_MIT18_357F10_Lecture19.pdf),
  MIT OpenCourseWare, 18.357 *Interfacial Phenomena*, Fall 2010, lecture 19,
  (19.4), p. 78; p. 79, opening note on infinite depth, definition of capillary
  length and minimum before (19.5). Here $\gamma=\sigma$.
