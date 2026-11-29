# Regularity of the Euclidean Schwarzschild metric fixes its period

The Euclidean time of a Schwarzschild black hole of mass $M>0$ has regular period $8\pi M$ in geometric units. Any other positive period leaves a conical point at the horizon.

Let $M>0$ and $\beta>0$. Take the radial Euclidean section of the [Schwarzschild metric](schwarzschild-metric.md) on $r>2M$, with $\tau\in\mathbb R/\beta\mathbb Z$:

$$h_\beta=(1-2M/r)\,d\tau^2+(1-2M/r)^{-1}\,dr^2.$$

1. If $\beta=8\pi M$, adding the point $r=2M$ to this cylinder gives a surface homeomorphic to the plane, across whose centre $h_\beta$ extends smoothly and nondegenerately.
2. Otherwise the completion has a conical point of total angle $\beta/(4M)$; there is no such smooth extension.

The same period makes the four-dimensional section smooth: its spherical factor $r^2 d\Omega^2$ extends across the added two-sphere. Identifying the inverse period with the Hawking temperature requires the thermal-state argument; it is not a conclusion of the geometric theorem.

## Depends on

- [Schwarzschild metric](schwarzschild-metric.md)

## Proof depends on

- [Euclidean regularity at a non-extremal horizon](euclidean-regularity-at-a-nonextremal-horizon.md)

## Expansion

Apply the simple-zero criterion to $f(r)=1-2M/r$ at $r_0=2M$. Here $f'(2M)=1/(2M)$, so $\kappa=f'(2M)/2=1/(4M)$. The criterion gives the period $2\pi/\kappa$ and the angle $\kappa\beta$, without a second derivation of the general extension theorem. In its smooth radial coordinates $r-2M$ is smooth in squared distance from the centre. This also extends the spherical factor, which is nonzero at $2M$. The thermal interpretation through the KMS property is a separate physical input.

## Sources

- G. W. Gibbons and S. W. Hawking, "Action integrals and partition functions in quantum gravity", Physical Review D 15 (1977), 2752–2756. https://doi.org/10.1103/PhysRevD.15.2752
- S. W. Hawking, "Particle creation by black holes", Communications in Mathematical Physics 43 (1975), 199–220. https://doi.org/10.1007/BF02345020
- T. Hartman, [*Lectures on Quantum Gravity and Black Holes*](https://www.hartmanhep.net/topics2015/gravity-lectures.pdf), §§3.2–3.3, Eqs. (3.15)–(3.17): regular polar angle, Schwarzschild imaginary-time period $8\pi M$, and its thermal interpretation.
- H. S. Reall, [*Black Holes*](http://www.damtp.cam.ac.uk/user/hsr1000/black_holes_lectures_2024.pdf), Part III, Cambridge (2024), §2.13, Eq. (2.40), for the circumference-to-radius obstruction at a conical point.
