# Two global phase portraits of the SIS model

This page answers how many topologically different global phase portraits the SIS epidemic system can have on the whole plane, compactified to the Poincaré disc, as its real parameters vary with $bm\neq0$.

**Setting.** For a population of constant size $k>0$ with births $mk$, per-capita death rate $m$, infectivity $b$ and recovery rate $c$, the susceptible–infected–susceptible (SIS) model is the quadratic planar system

$$\dot x=-bxy-mx+cy+mk,\qquad \dot y=bxy-(m+c)y,$$

with $x$ the susceptible and $y$ the infected part of the population. It is studied on the whole plane, compactified to the Poincaré disc, for $bm\neq0$. Its finite equilibria are the disease-free state $q=(k,0)$ and the state $p=\big(\tfrac{m+c}{b},\,k-\tfrac{m+c}{b}\big)$.

In the Poincaré compactification, the plane is carried by central projection to the unit sphere $\mathbb S^2$, and its equator represents infinity. The vector field extends to an analytic vector field on $\mathbb S^2$. The Poincaré disc is the projection of the closed northern hemisphere to the plane $y_3=0$. The phase portrait on the Poincaré disc is this closed disc together with the orbits of the extended field.

Two such systems are topologically equivalent if a homeomorphism of $\mathbb S^2$ that preserves the equator carries the orbits of one extended flow to the orbits of the other. Reversal of time replaces $t$ by $-t$, so it reverses the direction of every orbit.

At an equilibrium, let $\delta$ and $\tau$ be the determinant and the trace of the Jacobian matrix. A saddle has $\delta<0$, and a node has $\delta>0$ and $\tau^2-4\delta\ge0$. A saddle-node is an isolated equilibrium whose neighbourhood is the union of two hyperbolic sectors and one parabolic sector.

**Theorem.** Let $bm\neq0$. Up to topological equivalence and reversal of time, the phase portrait on the Poincaré disc is one of exactly two: the generic portrait, with one saddle and one node among $p,q$ (when $m\neq bk-c$), and the degenerate portrait, with a single saddle-node $p=q$ (when $m=bk-c$).

## Expansion

With the invariant lines separating the disc and the local pictures fixed, the Poincaré–Bendixson theory (no periodic orbits can cross the invariant lines) leaves only the two global configurations.

## Sources

- Regilene D. S. Oliveira, Alex C. Rezende, "Global phase portraits of a SIS model", arXiv:1205.6015 (2012), Theorem 1.1, <https://doi.org/10.48550/arXiv.1205.6015>.
