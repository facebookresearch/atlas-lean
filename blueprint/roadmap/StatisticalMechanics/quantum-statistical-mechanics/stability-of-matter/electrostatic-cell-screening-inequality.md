# Lieb–Yau electrostatic cell inequality

Partitioning $\mathbb{R}^3$ into Voronoi cells around $K$ nuclei of charge $Z > 0$ bounds the electrostatic energy of any charge density $\rho$ interacting with all outside-cell nuclei below by the positive nearest-neighbor screening energy $\frac{1}{8}\sum_{j=1}^K Z^2 / D_j$.

Let $K \ge 1$, let $R_1, \dots, R_K \in \mathbb{R}^3$ be pairwise distinct nuclear positions with equal positive charge $Z > 0$, and let $\Gamma_j$ be the Voronoi cell of nucleus $j$ (all $x \in \mathbb{R}^3$ with $|x - R_j| \le |x - R_k|$ for every $k$), with half-nearest-neighbor distance

$$
D_j = \frac{1}{2} \min_{k \neq j} |R_j - R_k| > 0
\qquad (D_1 = +\infty \text{ if } K = 1).
$$

For $x \in \mathbb{R}^3$, let $\delta(x) = \min_{1 \le k \le K} |x - R_k|$ be the distance to the nearest nucleus, and define the outside-cell nuclear potential $\Phi(x)$ by

$$
\Phi(x) = \sum_{k=1}^{K} \frac{Z}{|x - R_k|} - \frac{Z}{\delta(x)},
$$

so that on the interior of $\Gamma_j$, $\Phi(x) = \sum_{k \neq j} Z / |x - R_k|$ is harmonic.

**Lemma (Lieb–Yau, 1988; Lieb–Seiringer, Chapter 5).** For any nonnegative charge density $\rho \in L^1(\mathbb{R}^3)$ with finite direct Coulomb energy $D(\rho, \rho) < \infty$ (and more generally any finite signed measure $\mu$ with $D(\mu, \mu) < \infty$),

$$
D(\rho, \rho) - \int_{\mathbb{R}^3} \Phi(x)\, \rho(x)\, dx + \sum_{1 \le j < k \le K} \frac{Z^2}{|R_j - R_k|} \ge \frac{1}{8} \sum_{j=1}^{K} \frac{Z^2}{D_j}.
$$

Equivalently, subtracting the nearest-nucleus attraction $-\int \frac{Z}{\delta(x)}\rho(x)\,dx$ from both sides reduces the multi-center Coulomb functional with $K$ nuclei to a sum of independent single-nucleus Voronoi-cell problems plus the strictly positive repulsive screening energy $\frac{1}{8} \sum_j Z^2 / D_j$ (generalizing Baxter's 1980 cell bound to arbitrary charge densities).

## Depends on

- [Many-body non-relativistic Coulomb Hamiltonian](many-body-coulomb-hamiltonian.md): nuclear positions $R_j$, charges, and Coulomb repulsion
- [Thomas–Fermi energy functional](thomas-fermi-energy-functional.md): direct Coulomb self-energy $D(\rho, \rho)$

## Proof depends on

- [Many-body non-relativistic Coulomb Hamiltonian](many-body-coulomb-hamiltonian.md): nuclear repulsion sum $\sum_{j<k} Z^2 / |R_j - R_k|$
- [Thomas–Fermi energy functional](thomas-fermi-energy-functional.md): direct Coulomb quadratic form $D(\rho, \rho)$

## Sources

- E. H. Lieb and H.-T. Yau, "The stability and instability of relativistic matter", *Communications in Mathematical Physics* 118 (1988), 177–213, Theorem 6, [doi:10.1007/BF01218577](https://doi.org/10.1007/BF01218577).
- E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2010, Chapter 5, Theorem 5.3, [doi:10.1017/CBO9780511819681](https://doi.org/10.1017/CBO9780511819681).
- J. R. Baxter, "Inequalities for potentials of particle systems", *Illinois Journal of Mathematics* 24 (1980), 645–652, [doi:10.1215/ijm/1256047480](https://doi.org/10.1215/ijm/1256047480).
