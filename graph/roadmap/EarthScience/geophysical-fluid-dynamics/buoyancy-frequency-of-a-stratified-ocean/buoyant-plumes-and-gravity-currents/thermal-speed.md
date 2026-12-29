# Speed of an entraining thermal in uniform fluid

A thermal is an isolated parcel of buoyant fluid. Consider one rising in an unbounded, homogeneous fluid at rest. For time $t>0$ from a virtual origin, let $R(t)>0$ be its radius, $V(t)=mR(t)^3$ its volume and $w(t)>0$ its vertical speed. The shape factor $m>0$ and entrainment parameter $a>0$ are constants. The total buoyancy $B=Vb>0$ is constant, where $b$ is the mean upward buoyancy acceleration.

Suppose $V$ and $Vw$ are differentiable and obey the entrainment and momentum balances with added mass equal to half the displaced mass:

$$
\frac{dV}{dt}=aR^2 w,\qquad
\frac{d}{dt}\left(\frac32 Vw\right)=B.
$$

At the virtual origin impose only the limits $V(t)\to0$ and $V(t)w(t)\to0$ as $t\downarrow0$. No finite speed or buoyancy per unit volume is prescribed there.

Then the rise speed for each $t>0$ is

$$
w(t)=\left(\frac{9m^2}{4a^3}\right)^{1/4}\frac{B^{1/4}}{\sqrt{t}}.
$$

## Depends on

- [Buoyancy acceleration of a displaced Boussinesq parcel](../boussinesq-buoyancy-accel.md)

## Proof depends on

None.

## Sources

- [B. Cushman-Roisin, *Environmental Fluid Mechanics: Plumes & Thermals*, Dartmouth ENGS 151, Spring 2026, pp. 7–9, especially the budgets and speed formula on p. 9][cushman2026plumes].
- [B. Cushman-Roisin, *Environmental Fluid Mechanics*, Dartmouth course text, July 2022, §10.4, pp. 174–175, equations (10.30)–(10.34) and the virtual time origin following them][cushman2022environmental].

[cushman2026plumes]: https://cushman.host.dartmouth.edu/courses/engs151/EFM-Plumes-Thermals.pdf
[cushman2022environmental]: https://cushman.host.dartmouth.edu/books/EFM/chap10.pdf
