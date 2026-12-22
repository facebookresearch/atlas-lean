# Capillary–gravity dispersion in finite depth

Let $g,H,\rho,\gamma>0$ denote gravitational acceleration, depth, constant liquid
density and constant surface tension. Consider the linearised water-wave problem
with no dependence on the transverse coordinate. Keep the interior equation,
bed condition and kinematic condition, but replace the dynamic condition by

$$
\phi_t(x,0,t)+g\eta(x,t)-\frac{\gamma}{\rho}\eta_{xx}(x,t)=0.
$$

Here $x\in\mathbb R$ is horizontal position, $z\in[-H,0]$ is height and
$t\in\mathbb R$ is time. Suppose the elevation $\eta$ and velocity potential $\phi$

$$
\eta(x,t)=a\cos(kx-\omega t),\qquad
\phi(x,z,t)=b\,\frac{\cosh(k(z+H))}{\cosh(kH)}\sin(kx-\omega t)
$$

solve this problem, with $a,b\in\mathbb R$ and $a\ne0$. Assume the wavenumber $k$
and angular frequency $\omega$ are positive. Then, with capillary
length $\ell_c=\sqrt{\gamma/(\rho g)}$,

$$
\omega^2=gk(1+\ell_c^2 k^2)\tanh(kH).
$$

## Depends on

- [Linearised water-wave problem over a flat bed](linearised-water-wave-problem.md)

## Proof depends on

- [Travelling gravity waves in finite depth](travelling-gravity-wave.md)

## Sources

- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf),
  Cambridge lecture notes, PDF dated 10 June 2026, §4.1.2, (4.9)–(4.10) and
  the depth profile, pp. 115–117; §4.1.3, (4.20)–(4.24), pp. 122–123.
  We take real parts, set the depth factor to one at $z=0$ and choose
  $\tilde f(t)=0$ in (4.21) for this nonconstant mode.
- J. W. M. Bush, [*Water waves*](https://ocw.mit.edu/courses/18-357-interfacial-phenomena-fall-2010/229785489c81648500f89044a97c0e51_MIT18_357F10_Lecture19.pdf),
  MIT OpenCourseWare, 18.357 *Interfacial Phenomena*, Fall 2010, lecture 19,
  p. 78, linearised boundary conditions and (19.4). Here $H,\gamma,\eta$
  replace $h,\sigma,\zeta$.
