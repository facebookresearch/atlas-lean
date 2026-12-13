# MacCullagh's gravitational quadrupole theorem

Far from a bounded body, its Newtonian potential equals the point-mass term plus a quadrupole term fixed by the inertia tensor, with an explicit bound on the remainder.

Let $\rho\in{L^\infty(\mathbb{R}^3)}$, $\rho\ge0$, vanish outside the closed ball $|\mathbf{y}|\le{a}$, have mass $M=\int\rho\gt0$ and center of mass at the origin, $\int\rho(\mathbf{y})\mathbf{y}\,d\mathbf{y}=0$. Let

$$
I_{ij} = \int\rho(\mathbf{y})\left(|\mathbf{y}|^2\delta_{ij} - y_iy_j\right)d\mathbf{y}, \qquad V(\mathbf{x}) = G\int\frac{\rho(\mathbf{y})}{|\mathbf{x}-\mathbf{y}|}\,d\mathbf{y},
$$

with principal moments $A,B,C$, so that $\operatorname{tr}I=A+B+C$. For $\mathbf{x}=r\hat{\mathbf{x}}$ with $r\gt{a}$ and $|\hat{\mathbf{x}}|=1$, let $I_{\hat{x}}=\hat{\mathbf{x}}\cdot{I}\hat{\mathbf{x}}$ be the moment of inertia about the line through the origin in direction $\hat{\mathbf{x}}$. Then

$$
V(\mathbf{x}) = \frac{GM}{r} + \frac{G\left(A+B+C-3I_{\hat{x}}\right)}{2r^3} + E(\mathbf{x}), \qquad |E(\mathbf{x})| \le \frac{GMa^3}{r^3(r-a)}.
$$

If moreover the body is axially symmetric about the $z$-axis, so $A=B$, then with co-latitude $\theta$,

$$
V(r,\theta) = \frac{GM}{r}\left[1 - J_2\left(\frac{a}{r}\right)^2P_2(\cos\theta)\right] + E, \qquad J_2 = \frac{C-A}{Ma^2}, \qquad P_2(t) = \frac{3t^2-1}{2}.
$$

## Depends on

- [Shell theorem](../../../Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md)
- [Torque-free rigid body conserved quantities](../../../Physics/classical-mechanics/rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/torque-free-conserved.md)

## Proof depends on

- [Shell theorem](../../../Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md)

## Sources

- J. MacCullagh, *The Collected Works of James MacCullagh*, edited by J. H. Jellett and S. Haughton, Hodges, Figgis, Dublin, 1880, [DOI:10.5962/bhl.title.33025](https://doi.org/10.5962/bhl.title.33025).
- W. A. Heiskanen and H. Moritz, *Physical Geodesy*, W. H. Freeman, San Francisco, 1967, pp. 491-492, [DOI:10.1007/bf02525647](https://doi.org/10.1007/bf02525647).
- H. Jeffreys, *The Earth: Its Origin, History and Physical Constitution*, 6th edition, Cambridge University Press, 1976.
