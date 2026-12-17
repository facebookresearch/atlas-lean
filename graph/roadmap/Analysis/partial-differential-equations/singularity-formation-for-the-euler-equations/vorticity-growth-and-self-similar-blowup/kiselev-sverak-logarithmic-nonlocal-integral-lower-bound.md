# Logarithmic lower bound for the nonlocal vorticity integral

Fix an odd-symmetric disk Euler solution in the [disk setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md). Suppose that, for sufficiently small $\delta>0$, the smooth initial data satisfy

$$
0\le\omega_0(x)\le 1\quad(x\in D^+),\qquad
\omega_0(x)=1\quad(x\in D^+,\ x_1\ge\delta).
$$

Write

$$
Q(x_1,x_2)=D^+\cap\{y:y_1\ge x_1,\ y_2\ge x_2\},\qquad
\Omega(x_1,x_2,t)=\frac{4}{\pi}
\int_{Q(x_1,x_2)}\frac{y_1y_2}{|y|^4}\omega(y,t)\,dy.
$$

There are positive universal constants $c_1,c_2,C_1$ such that, for every $t\ge 0$ and $x\in D^+$ with $|x|<\delta$,

$$
\Omega(x_1,x_2,t)
\ge c_1\int_{c_2\sqrt{\delta}}^1
\int_{\pi/6}^{\pi/3}\frac{1}{r}\,d\phi\,dr
\ge C_1\log\delta^{-1}.
$$

Here $r$ and $\phi$ are polar coordinates about the origin.

## Depends on

- [Odd-symmetric disk Euler setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md)

## Proof depends on

- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [Measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Expansion

- Prove that for a smooth incompressible two-dimensional Euler flow on $D$, the Lebesgue area of $\{y \in D^+ : \omega(y, t) = 1\}$ is constant in $t \ge 0$ (stated without proof in Kiselev and Šverák, 2014, arXiv:1310.4799v5, Section 3, before Equation (3.15), p. 8).
- Prove that for every [measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) subset $E \subseteq D^+$ and $\lambda > 0$ whose superlevel set $S_\lambda := \{y \in Q(x_1, x_2) : y_1 y_2 / |y|^4 \ge \lambda\}$ satisfies $|S_\lambda| \ge |D^+ \setminus E|$, the integral obeys $\int_{Q(x_1, x_2) \cap E} (y_1 y_2 / |y|^4)\,dy \ge \int_{Q(x_1, x_2) \setminus S_\lambda} (y_1 y_2 / |y|^4)\,dy$ (stated without proof in Kiselev and Šverák, 2014, arXiv:1310.4799v5, Section 3, before Equation (3.15), p. 8).

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 3, logarithmic lower estimate for the integral in the velocity representation; Section 4, opening initial-data choice, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
- arXiv:1310.4799v5 (2014), read; published as A. Kiselev and V. Šverák, "Small scale creation for solutions of the incompressible two-dimensional Euler equation", *Annals of Mathematics* (2) 180(3) (2014), 1205–1220, doi:10.4007/annals.2014.180.3.9.
