# Travelling gravity waves in finite depth

In the linearised gravity-wave problem fix depth $H>0$, gravitational
acceleration $g>0$, wavenumber $k>0$ and real amplitude $a\ne0$.
Consider waves independent of the transverse coordinate $y$, with horizontal
coordinate $x\in\mathbb R$, height $-H\le z\le0$ and time $t\in\mathbb R$.
For angular frequency $\omega\ge0$ and $b\in\mathbb R$, put $\theta=kx-\omega t$
and take the elevation and velocity potential to be

$$
\eta(x,t)=a\cos\theta,\qquad
\phi(x,z,t)=b\,\frac{\cosh(k(z+H))}{\cosh(kH)}\sin\theta.
$$

This pair solves the boundary-value problem precisely when

$$
\omega=\sqrt{gk\tanh(kH)},\qquad b=\frac{ga}{\sqrt{gk\tanh(kH)}}.
$$

## Depends on

- [Linearised water-wave problem over a flat bed](linearised-water-wave-problem.md)

## Proof depends on

- [Dispersion relation from the linearized free-surface conditions](dispersion-from-surface-conditions.md)
- [Surface gravity waves have positive squared frequency](dispersion-positive.md)

## Sources

- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf),
  Cambridge lecture notes, PDF dated 10 June 2026, §4.1.2, (4.9)–(4.11),
  pp. 115–116, and the two amplitude equations and dispersion relation on p. 117.
  These give the necessary conditions. We take real parts with coefficients
  $a$ for the elevation and $-ib$ for the surface potential, where $i^2=-1$.
- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb),
  6th ed. (1932), Dover printing (1945), Art. 228, (4)–(5), p. 364;
  Art. 229, (4), p. 366 and (10)–(12), p. 369, for the travelling solution.
  Here $z,H,\omega$ replace $y,h,\sigma$; the phase is advanced by $\pi/2$
  and the potential has the opposite sign.
