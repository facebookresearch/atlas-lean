# Planar hexagonal optimality and Gersho's conjecture

In two dimensions, the optimal $k$-point $L^2$ quantization energy on a compact Jordan-measurable region with continuous positive density obeys $k\,e_k^2(\rho) \to \frac{5}{18\sqrt{3}}(\int_\Omega \rho^{1/2}\,dx)^2$, with asymptotically optimal Voronoi cells asymptotically similar to regular hexagons.

Let $\Omega \subset \mathbb{R}^2$ be a compact Jordan-measurable set of positive area, and let $\rho \in C(\Omega)$ be strictly positive on $\Omega$. For each $k \ge 1$, let $e_k^2(\rho) = \inf_{Z \in (\mathbb{R}^2)^k} \mathcal{F}(Z)$ denote the minimal $k$-point $L^2$ quantization energy on $(\Omega, \rho)$.

**Planar hexagonal optimality (Fejes Tóth; Gruber).** As $k \to \infty$, the minimal planar quantization energy satisfies

$$
\lim_{k \to \infty} k\, e_k^2(\rho) = \frac{5}{18\sqrt{3}} \left(\int_\Omega \rho(x)^{1/2}\,dx\right)^2,
$$

where $\frac{5}{18\sqrt{3}} \approx 0.160375$ is the normalized polar second moment of a unit-area regular hexagon. Moreover, asymptotically optimal $k$-point Voronoi tessellations tile almost all of $\Omega$ by cells asymptotically similar to regular hexagons of local area proportional to $\rho(x)^{-1/2}$.

## Remarks

The source's claims beyond the statement above. Gersho (1979, Section IV, p. 375) writes: "We now make the basic conjecture that for $N$ sufficiently large the optimal (distortion-minimizing) quantizer for a random vector uniformly distributed on some convex set $S$ will have a partition whose regions are all congruent to some polytope $H$, with the possible exception of regions touching the boundary of $S$. In other words, the optimal partition is essentially a tessellation of $S$." For $d = 3$, Gersho (1979, Section VII, p. 378) evaluates the truncated octahedron's normalized inertia as $\frac{19}{64 \cdot 2^{1/3}} \approx 0.23563$ and states: "The truncated octahedron is clearly the best parallelohedron and is very likely the optimal polyhedron."

Status (11 December 2026): open for $d \ge 3$ (R. Choksi and X. Y. Lu, *Bounds on the Geometric Complexity of Optimal Centroidal Voronoi Tesselations in 3D*, Commun. Math. Phys. 377(3) (2020), 2429–2450, Abstract, noting that Gersho's conjecture in 3D "remains to date open").

## Depends on

- [Centroidal Voronoi tessellation and quantization energy](centroidal-voronoi-tessellation-and-energy.md)

## Proof depends on

- [Centroidal Voronoi tessellation and quantization energy](centroidal-voronoi-tessellation-and-energy.md)

## Sources

- [P. M. Gruber, *Optimum quantization and its applications*, Adv. Math. 186(2) (2004), 456–497](https://doi.org/10.1016/j.aim.2003.07.017), Sections 2 and 3.
- [L. Fejes Tóth, *Lagerungen in der Ebene, auf der Kugel und im Raum*, Grundlehren der mathematischen Wissenschaften 65, Springer, 1953](https://doi.org/10.1007/978-3-662-01206-2), Chapter III.
- [A. Gersho, *Asymptotically optimal block quantization*, IEEE Trans. Inform. Theory 25(4) (1979), 373–380](https://doi.org/10.1109/tit.1979.1056067), Section IV (p. 375) and Section VII (p. 378).
- [R. Choksi and X. Y. Lu, *Bounds on the Geometric Complexity of Optimal Centroidal Voronoi Tesselations in 3D*, Commun. Math. Phys. 377(3) (2020), 2429–2450](https://doi.org/10.1007/s00220-020-03789-y), Abstract.
- [Q. Du, V. Faber and M. Gunzburger, *Centroidal Voronoi Tessellations: Applications and Algorithms*, SIAM Review 41(4) (1999), 637–676](https://doi.org/10.1137/s0036144599352836), Section 5.
