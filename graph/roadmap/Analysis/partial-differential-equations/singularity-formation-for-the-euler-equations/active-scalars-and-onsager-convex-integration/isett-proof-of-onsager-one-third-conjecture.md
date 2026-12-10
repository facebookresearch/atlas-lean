# Isett's convex-integration proof of Onsager's 1/3 conjecture

For every Hölder exponent $\beta < 1/3$, there exist nontrivial compactly supported in time (and energy-dissipating) $C^\beta$ weak solutions of the three-dimensional periodic incompressible Euler equations, establishing the flexible direction of Onsager's conjecture.

**Theorem (Isett; Buckmaster–De Lellis–Székelyhidi–Vicol).** Let $\beta \in (0, 1/3)$ and $T > 0$.

1. **Non-uniqueness and compact support in time (Isett 2018, Theorem 1):** There exists a nonzero weak solution $(v, p)$ of the three-dimensional incompressible Euler equations on $\mathbb{T}^3 \times \mathbb{R}$ belonging to $C^\beta_{t,x}(\mathbb{T}^3 \times \mathbb{R})$ whose support in time is compact (so $v(\cdot, t) \equiv 0$ outside a bounded time interval, violating energy conservation).
2. **Prescribed dissipative energy profile (Buckmaster–De Lellis–Székelyhidi–Vicol 2019, Theorem 1.1):** For any smooth strictly positive function $e : [0, T] \to (0, \infty)$ (in particular, strictly decreasing energy profiles corresponding to admissible dissipative solutions), there exists a weak solution $v \in C^\beta(\mathbb{T}^3 \times [0, T]; \mathbb{R}^3)$ of the three-dimensional incompressible Euler equations satisfying

$$
\int_{\mathbb{T}^3} |v(x, t)|^2 \, dx = e(t) \qquad \text{for all } t \in [0, T].
$$

## Depends on

- [Convex-integration Reynolds-stress reduction step and 1/3 regularity scaling](convex-integration-reynolds-stress-reduction-step.md)
- [Constantin–E–Titi energy conservation above the Onsager 1/3 threshold](constantin-e-titi-onsager-energy-conservation.md)

## Proof depends on

- [Convex-integration Reynolds-stress reduction step and 1/3 regularity scaling](convex-integration-reynolds-stress-reduction-step.md)

## Expansion

A complete expansion splits the proof into: (1) initialization of the convex-integration iteration at $(v_0, p_0, \mathring{R}_0) = (0, 0, 0)$ via rescaling of the prescribed energy profile $e(t)$; (2) repeated application of Proposition 2.1 yielding a sequence of smooth Euler–Reynolds triples $(v_q, p_q, \mathring{R}_q)$; (3) interpolation between the $C^0$ and $C^1$ increment bounds (2.12) proving Cauchy convergence of $v_q$ in $C^{\beta'}(\mathbb{T}^3 \times [0, T])$ for every $\beta' < \beta$; and (4) passage to the limit $\mathring{R}_q \to 0$ uniformly and $\int |v_q|^2 \to e(t)$ verifying that $v$ is a $C^{\beta'}$ weak Euler solution with prescribed energy $e(t)$.

## Sources

- P. Isett, *A proof of Onsager's conjecture*, Ann. of Math. (2) 188(3) (2018), 871–963, Theorem 1, [DOI:10.4007/annals.2018.188.3.4](https://doi.org/10.4007/annals.2018.188.3.4).
- T. Buckmaster, C. De Lellis, L. Székelyhidi Jr., and V. Vicol, *Onsager's conjecture for admissible weak solutions*, Commun. Pure Appl. Math. 72(2) (2019), 229–274, Theorem 1.1, [DOI:10.1002/cpa.21781](https://doi.org/10.1002/cpa.21781).
