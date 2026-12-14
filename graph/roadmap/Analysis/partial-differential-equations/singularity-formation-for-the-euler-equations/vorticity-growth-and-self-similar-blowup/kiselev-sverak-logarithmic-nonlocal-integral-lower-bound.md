# Logarithmic lower bound for the nonlocal vorticity integral

**Lemma.** Fix an odd-symmetric disk Euler solution in the [disk setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md), with $D^+=D\cap\{x_1\ge 0\}$. Suppose that, for sufficiently small $\delta>0$, the smooth initial data satisfy

$$
0\le\omega_0(x)\le 1\quad(x\in D^+),\qquad
\omega_0(x)=1\quad(x\in D^+,\ x_1\ge\delta).
$$

The initial data vanish on the vertical axis by odd symmetry. Write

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

Here $r$ and $\phi$ are polar coordinates about the origin; $\delta$ is chosen small enough that $c_2\sqrt{\delta}<1$.

## Depends on

- [Odd-symmetric disk Euler setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md)
- [Kiselev–Šverák near-boundary velocity Key Lemma](kiselev-sverak-near-boundary-velocity-key-lemma.md)
- [Vorticity](../vorticity.md)
- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Proof depends on

- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- Kiselev–Šverák, Section 3, preservation of the vorticity distribution, the area bound $2\delta$ in $D^+$, and concentration of the subunit-vorticity region at small radii.

## Expansion

Put preservation of sign and of the vorticity distribution by the incompressible flow on result pages. Expand the area bound for the complement of the set where $\omega=1$ and the minimizing radial-arrangement argument leading to the cutoff $c_2\sqrt{\delta}$. Establish the endpoint cases on the vertical axis, including the origin.

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 3, logarithmic lower estimate for the integral in the velocity representation; Section 4, opening initial-data choice, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
