# Exact Third and Fourth Virial Coefficients of Hard Spheres

For three-dimensional hard spheres the second, third and fourth virial coefficients have exact closed forms in terms of $b=2\pi\sigma^3/3$, with $B_3=\tfrac58b^2$ and $B_4\approx0.28695\,b^3$ involving $\sqrt2$, $\pi$ and $\arccos(1/3)$.

Let $\sigma>0$ and let $f(\mathbf r)=-\mathbf 1\{|\mathbf r|<\sigma\}$ be the hard-sphere Mayer function on $\mathbb{R}^3$. Write $f_{ij}=f(\mathbf r_i-\mathbf r_j)$ and fix $\mathbf r_1=0$. The virial coefficients are the cluster integrals

$$
B_2=-\frac12\int f_{12}\,d\mathbf r_2,\qquad B_3=-\frac13\iint f_{12}f_{13}f_{23}\,d\mathbf r_2\,d\mathbf r_3,
$$

$$
B_4=-\frac18\iiint\bigl(3f_{12}f_{23}f_{34}f_{41}+6f_{12}f_{23}f_{34}f_{41}f_{13}+f_{12}f_{13}f_{14}f_{23}f_{24}f_{34}\bigr)\,d\mathbf r_2\,d\mathbf r_3\,d\mathbf r_4 ,
$$

which are the coefficients of $\rho^2,\rho^3,\rho^4$ in the low-density expansion of $\beta p$.

**Theorem.** With $b=2\pi\sigma^3/3$,

$$
B_2=b,\qquad B_3=\frac58\,b^2,\qquad B_4=\Bigl(\frac{2707}{4480}+\frac{219\sqrt2}{2240\,\pi}-\frac{4131}{4480\,\pi}\arccos\frac13\Bigr)b^3 .
$$

Numerically $B_4/b^3=0.28695\ldots$.

## Context

These are the only hard-sphere virial coefficients beyond the second known in closed form in three dimensions, and they anchor all hard-sphere equations of state and tests of integral-equation closures. The fourth coefficient required a genuinely four-body geometric integration.

## Depends on

None.

## Proof depends on

None.

## Expansion

$B_2$ is half the volume of a ball of radius $\sigma$, and $B_3$ follows from the volume of the lens-shaped intersection of two balls of radius $\sigma$ at distance $r$, namely $\tfrac{\pi}{12}(4\sigma+r)(2\sigma-r)^2$, integrated over $r<\sigma$. For $B_4$ the ring integral is computed by convolution: it equals the integral over $\mathbf r$ of the square of the lens volume, while the diagonal-ring and complete-graph integrals reduce to volumes of intersections of three balls, evaluated in closed form with spherical-triangle geometry. Summing the three contributions with weights $3,6,1$ gives the stated constant. Prerequisites include volumes of two- and three-ball intersections, Fubini on $(\mathbb{R}^3)^3$, and certified evaluation of the resulting elementary integrals.

## Sources

- [B. R. A. Nijboer and L. van Hove, Radial distribution function of a gas of hard spheres and the superposition approximation, Phys. Rev. 85 (1952) 777-783](https://doi.org/10.1103/PhysRev.85.777)
