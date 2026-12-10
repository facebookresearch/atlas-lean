# Infinite singular points of the SIS model

This page is about the behaviour at infinity of the SIS epidemic system. It asks where its Poincaré compactification has singular points on the boundary circle of the Poincaré disc, and what local type each of these points has.

**Setting.** For a population of constant size $k>0$ with births $mk$, per-capita death rate $m$, infectivity $b$ and recovery rate $c$, the susceptible–infected–susceptible (SIS) model is the quadratic planar system

$$\dot x=-bxy-mx+cy+mk,\qquad \dot y=bxy-(m+c)y,$$

with $x$ the susceptible and $y$ the infected part of the population. It is studied on the whole plane, compactified to the Poincaré disc, for $bm\neq0$.

**Poincaré disc.** In the Poincaré compactification, the plane is identified with the tangent plane to the unit sphere $\mathbb S^2=\{(y_1,y_2,y_3):y_1^2+y_2^2+y_3^2=1\}$ at $(0,0,1)$ and carried to the sphere by central projection. The equator $\mathbb S^1=\{y_3=0\}$ represents infinity: the point $(d_1,d_2,0)$ of the equator is the end of the plane in the direction $(d_1,d_2)$. The polynomial vector field extends to an analytic vector field on $\mathbb S^2$, and the equator is invariant under it. The Poincaré disc is the projection of the closed northern hemisphere to the plane $y_3=0$. The infinite singular points are the singular points of the extended field on the equator, that is, on the boundary circle of the disc.

**Charts.** The four standard charts are $U_1,V_1,U_2,V_2$, with $U_i=\{y\in\mathbb S^2: y_i>0\}$ and $V_i=\{y\in\mathbb S^2: y_i<0\}$. In $U_1$ the coordinates $(u,v)$ satisfy $x=1/v$ and $y=u/v$, and in $U_2$ they satisfy $x=u/v$ and $y=1/v$. In each chart, $v=0$ is infinity. The origins of $U_1$, $V_1$, $U_2$ and $V_2$ are the points $(1,0,0)$, $(-1,0,0)$, $(0,1,0)$ and $(0,-1,0)$ of the equator, that is, the directions of the positive $x$-axis, the negative $x$-axis, the positive $y$-axis and the negative $y$-axis. The direction $x+y=0$ is the pair of opposite points $\pm(1,-1,0)/\sqrt2$ of the equator.

**Local types.** A node is a singular point at which the Jacobian, in a chart, has two real nonzero eigenvalues of the same sign. A saddle-node is an isolated singular point whose neighbourhood is the union of two hyperbolic sectors and one parabolic sector.

**Proposition.** Let $bm\neq0$. The infinite singular points are the origins of the four standard charts, all saddle-nodes, together with a diametrically opposite pair of nodes at infinity in the direction $x+y=0$ (the source lists it once: its Proposition 3.2 names the point $(-1,0)$ of the charts $U_1$ and $U_2$, which are the two opposite directions $(1,-1)$ and $(-1,1)$).

## Expansion

Infinite singular points are found in the charts $U_i,V_i$ of the Poincaré compactification and analyzed the same way as the finite equilibria, by the determinant and trace of the Jacobian and, at semi-hyperbolic points, by the classical theorem on semi-hyperbolic points.

## Sources

- Regilene D. S. Oliveira, Alex C. Rezende, "Global phase portraits of a SIS model", arXiv:1205.6015 (2012), Proposition 3.2, <https://doi.org/10.48550/arXiv.1205.6015>.
