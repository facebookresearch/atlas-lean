# Planar hexagonal optimality and Gersho's conjecture

In two dimensions, the optimal $k$-point $L^2$ quantization energy on a compact Jordan-measurable region with continuous positive density obeys $k\,e_k^2(\rho) \to \frac{5}{18\sqrt{3}}(\int_\Omega \rho^{1/2}\,dx)^2$, with asymptotically optimal Voronoi cells asymptotically similar to regular hexagons.

Let $\Omega \subset \mathbb{R}^2$ be a compact Jordan-measurable set of positive area, and let $\rho \in C(\Omega)$ be strictly positive on $\Omega$. For each $k \ge 1$, let $e_k^2(\rho) = \inf_{Z \in (\mathbb{R}^2)^k} \mathcal{F}(Z)$ denote the minimal $k$-point $L^2$ quantization energy on $(\Omega, \rho)$.

**Planar hexagonal optimality (Fejes Tóth; Gruber).** As $k \to \infty$, the minimal planar quantization energy satisfies

$$
\lim_{k \to \infty} k\, e_k^2(\rho) = \frac{5}{18\sqrt{3}} \left(\int_\Omega \rho(x)^{1/2}\,dx\right)^2,
$$

where $\frac{5}{18\sqrt{3}} \approx 0.160375$ is the normalized polar second moment of a unit-area regular hexagon (strictly below the square's $1/6 \approx 0.166667$). Moreover, asymptotically optimal $k$-point Voronoi tessellations tile almost all of $\Omega$ by cells asymptotically similar to regular hexagons of local area proportional to $\rho(x)^{-1/2}$ (equivalently, the two-dimensional Zador constant is $Q_2(2) = \frac{5}{18\sqrt{3}}$).

## Remarks

**Gersho's conjecture ($d \ge 3$, open problem).** Gersho (1979) conjectured that for every dimension $d \ge 1$, asymptotically optimal $k$-point $L^2$ quantizers tile $\mathbb{R}^d$ (after local rescaling) by cells asymptotically similar to a single space-filling polytope $P_d^*$ achieving minimal normalized second moment among all space-filling polytopes, with $Q_2(d)$ equal to the normalized second moment of $P_d^*$. In $d = 3$, the conjectured optimal polytope is the Voronoi cell of the body-centered cubic (BCC) lattice (the regular truncated octahedron), with normalized second moment

$$
Q_2^{\mathrm{BCC}}(3) = \frac{19}{64 \cdot 2^{1/3}} \approx 0.235630 < \frac{1}{4}
$$

(strictly below the unit cube's $1/4$). This conjecture remains open for every $d \ge 3$.

## Depends on

- [Centroidal Voronoi tessellation and quantization energy](centroidal-voronoi-tessellation-and-energy.md)

## Proof depends on

- [Centroidal Voronoi tessellation and quantization energy](centroidal-voronoi-tessellation-and-energy.md)

## Sources

- [P. M. Gruber, *Optimum quantization and its applications*, Adv. Math. 186(2) (2004), 456–497](https://doi.org/10.1016/j.aim.2003.07.017), Sections 2 and 3.
- [L. Fejes Tóth, *Lagerungen in der Ebene, auf der Kugel und im Raum*, Grundlehren der mathematischen Wissenschaften 65, Springer, 1953](https://doi.org/10.1007/978-3-662-01206-2), Chapter III.
- [A. Gersho, *Asymptotically optimal block quantization*, IEEE Trans. Inform. Theory 25(4) (1979), 373–380](https://doi.org/10.1109/tit.1979.1056067), Section IV.
- [Q. Du, V. Faber and M. Gunzburger, *Centroidal Voronoi Tessellations: Applications and Algorithms*, SIAM Review 41(4) (1999), 637–676](https://doi.org/10.1137/s0036144599352836), Section 5.
