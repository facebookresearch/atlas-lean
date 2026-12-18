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

## Expansion

- Prove that for the fixed odd-symmetric solution, the Lebesgue area of $\{y \in D^+ : \omega(y, t) = 1\}$ is constant in $t \ge 0$ (stated without proof in Kiselev and Šverák, 2014, Section 3, p. 1213).
- Prove that among functions $w$ with $0\le w\le 1$ on the sector $\{2\delta\le r\le 1,\ \pi/6\le\phi\le\pi/3\}$ whose set $\{w<1\}$ has area at most $2\delta$, the integral $\int_{2\delta}^{1}\int_{\pi/6}^{\pi/3} w(r,\phi)\,r^{-1}\,d\phi\,dr$ is smallest when $\{w<1\}$ lies at the smallest values of $r$ (stated without proof in Kiselev and Šverák, 2014, Section 3, before (3.15), p. 1214).

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 3, logarithmic lower estimate for the integral in the velocity representation; Section 4, opening initial-data choice, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
- Read in the published version (*Annals of Mathematics* 180 (2014), 1205–1220, the journal's PDF); step locators are its printed pages.
