# Widom–Rowlinson continuum model and Ruelle's demixing phase transition

In the symmetric two-species hard-core Widom–Rowlinson fluid on $\mathbb{R}^d$ ($d \ge 2$), particles of opposite species cannot approach closer than $R > 0$; Ruelle proved that at high activity the species spontaneously demix into distinct infinite-volume Gibbs phases.

Let $d \ge 2$, fix an exclusion radius $R > 0$, and consider two species $A$ and $B$ of classical point particles in a bounded measurable domain $\Lambda \subset \mathbb{R}^d$ at equal activities $z_A = z_B = z > 0$. Particles of the same species do not interact, while every $A$-particle at $x_i$ and $B$-particle at $y_j$ experience a hard-core repulsion:

$$
U_{N_A, N_B}(x, y) = \begin{cases} 0 & \text{if } \|x_i - y_j\|_2 \ge R \text{ for all } 1 \le i \le N_A,\; 1 \le j \le N_B, \\ +\infty & \text{otherwise.} \end{cases}
$$

The finite-volume grand-canonical partition function with free boundary conditions (no particles outside $\Lambda$) is

$$
\Xi_\Lambda^{\mathrm{WR}}(z) = \sum_{N_A=0}^{\infty} \sum_{N_B=0}^{\infty} \frac{z^{N_A + N_B}}{N_A!\, N_B!} \int_{\Lambda^{N_A} \times \Lambda^{N_B}} e^{-U_{N_A, N_B}(x, y)}\, dx\, dy.
$$

With free boundary conditions, integrating out the $B$-particles yields the equivalent one-component *area-interaction* (penetrable-sphere) model for species $A$ alone with effective weight $\exp(z |\Lambda \setminus \bigcup_{i=1}^{N_A} B(x_i, R)|)$.

**Theorem (Ruelle, 1971).** For every dimension $d \ge 2$ and exclusion radius $R > 0$, there exists a critical activity threshold $z_0 = z_0(d, R) < \infty$ such that for all $z > z_0$, the symmetric Widom–Rowlinson model admits at least two distinct translation-invariant infinite-volume Gibbs measures $\mu_z^A \neq \mu_z^B$ exchanged by species swap $A \leftrightarrow B$, with strictly unequal species densities:

$$
\rho_A(\mu_z^A) > \rho_B(\mu_z^A),
\qquad
\rho_B(\mu_z^B) > \rho_A(\mu_z^B).
$$

This provides the first rigorous proof of a liquid–vapor / demixing phase transition for a translation-invariant continuum particle system with finite-range interactions.

## Depends on

- [Continuum grand-canonical partition function and grand potential](../../ensembles-and-thermodynamic-limit/ensembles-and-equivalence/grand-canonical-ensemble-and-grand-potential.md): continuum grand-canonical partition function and activity $z$
- [Canonical radial Gibbs weight in a finite box](../../gibbs-states-and-phase-transitions/continuum-radial-potentials/canonical-radial-weight.md): finite-box continuum hard-core radial weight convention
- [Peierls series](../../gibbs-states-and-phase-transitions/peierls-argument-for-the-ising-model/the-peierls-argument-contour-sums-and-the-long-r/peierls-bound.md): Peierls contour-sum convergence bound for exponential contour weights

## Proof depends on

- [Continuum grand-canonical partition function and grand potential](../../ensembles-and-thermodynamic-limit/ensembles-and-equivalence/grand-canonical-ensemble-and-grand-potential.md): grand-canonical Poisson-point-process measure on $\Lambda$
- [Peierls series](../../gibbs-states-and-phase-transitions/peierls-argument-for-the-ising-model/the-peierls-argument-contour-sums-and-the-long-r/peierls-bound.md): convergence of the discretized-cell contour sum at large activity

## Expansion

Decompose Ruelle's continuum Peierls argument into: (1) tiling $\mathbb{R}^d$ by cubes of side $\delta < R / (2\sqrt{d})$ so no cube can contain both $A$ and $B$ particles; (2) defining bad (empty or boundary) cubes separating pure-$A$ and pure-$B$ regions into lattice Peierls contours; (3) proving by species-flip symmetry on contour interiors that each contour of size $|\gamma|$ has probability at most $e^{-c z \delta^d |\gamma|}$; (4) summing over contours enclosing the origin at large $z$ to establish $\rho_A(\mu_z^A) > \rho_B(\mu_z^A)$.

## Sources

- B. Widom and J. S. Rowlinson, "New model for the study of liquid–vapor phase transitions", *Journal of Chemical Physics* 52 (1970), 1670–1684, [doi:10.1063/1.1673203](https://doi.org/10.1063/1.1673203).
- D. Ruelle, "Existence of a phase transition in a continuous classical system", *Physical Review Letters* 27 (1971), 1040–1041, [doi:10.1103/PhysRevLett.27.1040](https://doi.org/10.1103/PhysRevLett.27.1040).
- J. T. Chayes, L. Chayes, and R. Kotecký, "The analysis of the Widom–Rowlinson model by stochastic geometric methods", *Communications in Mathematical Physics* 172 (1995), 551–569, [doi:10.1007/BF02101808](https://doi.org/10.1007/BF02101808).
