# Maclaurin spheroid and Jacobi triaxial ellipsoid bifurcation theorem

A uniformly rotating homogeneous self-gravitating fluid ellipsoid is in equilibrium exactly on the Maclaurin sequence of oblate spheroids and the Jacobi sequence of triaxial ellipsoids, which branches from the Maclaurin sequence at eccentricity about $0.8127$.

Let a homogeneous incompressible fluid of density $\rho\gt0$, attracting itself by Newtonian gravitation, rotate rigidly with angular velocity $\Omega\ne0$ about the $x_3$-axis and occupy the ellipsoid $x_1^2/a_1^2+x_2^2/a_2^2+x_3^2/a_3^2\le1$ with $a_1\ge{a_2}\gt0$ and $a_3\gt0$. Define

$$
\Delta(u) = \sqrt{(a_1^2+u)(a_2^2+u)(a_3^2+u)}, \qquad A_i = a_1a_2a_3\int_0^\infty\frac{du}{(a_i^2+u)\Delta(u)}, \qquad A_{12} = a_1a_2a_3\int_0^\infty\frac{du}{(a_1^2+u)(a_2^2+u)\Delta(u)}.
$$

The ellipsoid is a figure of relative equilibrium (pressure positive inside and zero on the boundary) if and only if

$$
\left(A_1 - \tilde\Omega\right)a_1^2 = \left(A_2 - \tilde\Omega\right)a_2^2 = A_3a_3^2, \qquad \tilde\Omega = \frac{\Omega^2}{2\pi G\rho}.
$$

1. (Maclaurin spheroids.) If $a_1=a_2=a$ and $a_3=c$, equilibrium requires $c\lt{a}$, and with eccentricity $e=\sqrt{1-c^2/a^2}\in(0,1)$ it holds if and only if

    $$
    \frac{\Omega^2}{\pi G\rho} = \frac{2\sqrt{1-e^2}}{e^3}\left(3-2e^2\right)\arcsin e - \frac{6\left(1-e^2\right)}{e^2}.
    $$

    The right side vanishes as $e\to0$ and as $e\to1$ and has a single maximum, approximately $0.4493$, at $e\approx0.9300$; hence for $0\lt\Omega^2/(\pi{G}\rho)\lt0.4493$ there are exactly two Maclaurin spheroids of a given mass, and none for larger values.

2. (Jacobi ellipsoids.) If $a_1\gt{a_2}$, equilibrium holds if and only if

    $$
    a_1^2a_2^2A_{12} = a_3^2A_3 \qquad \text{and} \qquad \frac{\Omega^2}{2\pi G\rho} = A_1 - a_2^2A_{12},
    $$

    and then $a_1\gt{a_2}\gt{a_3}$. Up to scaling, the solutions form a one-parameter family along which $\Omega^2/(\pi{G}\rho)$ decreases strictly from approximately $0.3742$ to $0$ as $a_2/a_1$ decreases from $1$ to $0$.

3. (Bifurcation.) The Jacobi family meets the Maclaurin family exactly at the spheroid satisfying $a^4A_{11}=c^2A_3$, where $A_{11}$ is $A_{12}$ with $a_1=a_2=a$; this occurs at $e\approx0.8127$, $c/a\approx0.5827$ and $\Omega^2/(\pi{G}\rho)\approx0.3742$.

## Depends on

- [Shell theorem](../../../Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md)

## Proof depends on

- [Shell theorem](../../../Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md)

## Sources

- C. Maclaurin, *A Treatise of Fluxions*, Edinburgh, 1742.
- C. G. J. Jacobi, Über die Figur des Gleichgewichts, *Annalen der Physik und Chemie* 33 (1834), pp. 229-233, [DOI:10.1002/andp.18341090808](https://doi.org/10.1002/andp.18341090808).
- S. Chandrasekhar, *Ellipsoidal Figures of Equilibrium*, Yale University Press, New Haven, 1969.
- H. Poincaré, *Figures d'équilibre d'une masse fluide*, Naud, Paris, 1902.
