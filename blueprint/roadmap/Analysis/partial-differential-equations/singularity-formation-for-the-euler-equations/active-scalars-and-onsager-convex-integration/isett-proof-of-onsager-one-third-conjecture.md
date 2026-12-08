# Isett's convex-integration proof of Onsager's $1/3$ conjecture

For every Hölder exponent $\beta < 1/3$, there exist nontrivial $C^\beta$ weak solutions of the three-dimensional incompressible Euler equations that fail to conserve kinetic energy, proving sharpness of Onsager's $1/3$ threshold alongside Constantin–E–Titi's conservation theorem.

**Theorem (Isett; Buckmaster–De Lellis–Székelyhidi–Vicol).** Let $0 < \beta < 1/3$ and $T > 0$.

1. **Compactly supported in time (Isett 2018):** There exists a nonzero weak solution $(u, p)$ of the three-dimensional periodic incompressible Euler equations on $\mathbb{T}^3 \times \mathbb{R}$ with $u \in C^\beta(\mathbb{T}^3 \times \mathbb{R}; \mathbb{R}^3)$ whose support in time is compact and nonempty; in particular, its kinetic energy $E(t) = \frac{1}{2}\int_{\mathbb{T}^3} |u(x, t)|^2 \, dx$ vanishes outside a compact interval while being strictly positive on a nonempty open interval, violating energy conservation.
2. **Admissible strictly dissipative weak solutions (Buckmaster–De Lellis–Székelyhidi–Vicol 2019):** For any smooth strictly positive function $e : [0, T] \to (0, \infty)$ (in particular, any strictly decreasing energy profile), there exists a weak solution $u \in C^\beta(\mathbb{T}^3 \times [0, T]; \mathbb{R}^3)$ of the 3D periodic incompressible Euler equations with prescribed kinetic energy $\frac{1}{2}\int_{\mathbb{T}^3} |u(x, t)|^2 \, dx = e(t)$ for all $t \in [0, T]$.

Combined with Constantin–E–Titi energy conservation for $\alpha > 1/3$, this settles both directions of Onsager's 1949 conjecture.

## Depends on

- [Constantin–E–Titi energy conservation above the Onsager $1/3$ threshold](constantin-e-titi-onsager-energy-conservation.md)
- [Convex-integration Reynolds-stress reduction step and $1/3$ regularity scaling](convex-integration-reynolds-stress-reduction-step.md)

## Proof depends on

- [Constantin–E–Titi energy conservation above the Onsager $1/3$ threshold](constantin-e-titi-onsager-energy-conservation.md)
- [Convex-integration Reynolds-stress reduction step and $1/3$ regularity scaling](convex-integration-reynolds-stress-reduction-step.md)

## Expansion

A complete expansion breaks the proof into: (1) geometric lemma representing every symmetric matrix in a neighborhood of $I_3$ as a smooth positive linear combination of rank-one tensors $k_j \otimes k_j$ for rational directions $k_j \in \mathbb{Z}^3$; (2) construction of disjointly supported stationary periodic Mikado pipe flows in $\mathbb{T}^3$ avoiding pairwise interference; (3) temporal gluing step solving local classical Euler equations on intervals of length $\tau_q$ and patching them via a partition of unity so the new stress has disjoint temporal supports; (4) Schauder / stationary-phase bounds for the antidivergence operator $\mathcal{R}$ applied to oscillatory transport, Nash, and oscillation errors; and (5) iteration to $q \to \infty$ yielding $u \in C^\beta$ with $\mathring{R}_q \to 0$ and prescribed energy profile $e(t)$.

## Sources

- P. Isett, *A proof of Onsager's conjecture*, Ann. of Math. (2) 188(3) (2018), 871–963, Theorem 1, [DOI:10.4007/annals.2018.188.3.4](https://doi.org/10.4007/annals.2018.188.3.4).
- T. Buckmaster, C. De Lellis, L. Székelyhidi Jr., and V. Vicol, *Onsager's conjecture for admissible weak solutions*, Commun. Pure Appl. Math. 72(2) (2019), 229–274, Theorem 1.1, [DOI:10.1002/cpa.21781](https://doi.org/10.1002/cpa.21781).
- L. Onsager, *Statistical hydrodynamics*, Nuovo Cimento (9) 6(Suppl. 2) (1949), 279–287, [DOI:10.1007/bf02780991](https://doi.org/10.1007/bf02780991).
