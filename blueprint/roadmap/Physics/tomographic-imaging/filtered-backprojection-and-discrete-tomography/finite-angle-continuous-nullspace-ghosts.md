# Continuous finite-angle Radon null-space ghosts

For any finite set of projection angles in $[0, \pi)$, the continuous planar Radon transform has an infinite-dimensional smooth compactly supported null space, contrasting with finite-grid discretization where finitely many rays achieve full column rank.

**Theorem (Smith–Solmon–Wagner).** Let $\theta_1, \dots, \theta_m \in [0, \pi)$ be any finite collection of distinct projection angles ($m \ge 1$), let $K \subset \mathbb{R}^2$ be any compact set with nonempty interior, and let $K_0 \subset \operatorname{int}(K)$ be any compact subset. Then for every $f_0 \in C_c^\infty(K_0)$ there exists $f \in C_c^\infty(K)$ such that $f = f_0$ on $K_0$ and

$$(Rf)(p, \theta_j) = 0 \qquad \text{for all } p \in \mathbb{R} \text{ and all } j = 1, \dots, m.$$

In particular, choosing infinitely many nonzero functions $f_0 \in C_c^\infty(K_0)$ with pairwise disjoint supports produces infinitely many linearly independent nonzero smooth ghosts $f \in C_c^\infty(K)$ invisible to all $m$ continuous parallel-beam views.

## Expansion

A faithful expansion separates three steps from Smith, Solmon, and Wagner (1977): (1) construction of the $m$-th order directional differential operator

$$P(\partial) = \prod_{j=1}^m (-\sin\theta_j\,\partial_x + \cos\theta_j\,\partial_y)$$

whose action annihilates all line integrals along directions $\theta_1, \dots, \theta_m$ by integration by parts on $C_c^\infty(\mathbb{R}^2)$; (2) solving the inhomogeneous linear PDE $P(\partial) u = f_0$ locally on a neighborhood of $K_0$ inside $\operatorname{int}(K)$; and (3) multiplying $u$ by a cutoff $\chi \in C_c^\infty(K)$ equal to $1$ on $K_0$ and setting $f = P(\partial)(\chi u) \in C_c^\infty(K)$, which agrees with $f_0$ on $K_0$ while lying in the kernel of all $m$ Radon projections.

## Depends on

- [Radon transform on the plane](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/radon.md)

## Proof depends on

- [Radon transform on the plane](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/radon.md)

## Sources

- K. T. Smith, D. C. Solmon, and S. L. Wagner, "Practical and mathematical aspects of the problem of reconstructing objects from radiographs", *Bulletin of the American Mathematical Society* 83(6) (1977), 1227–1270 (indeterminacy theorem for finitely many radiographs), <https://doi.org/10.1090/S0002-9904-1977-14406-6>.
- F. Natterer, *The Mathematics of Computerized Tomography*, SIAM Classics in Applied Mathematics 32 (2001), Chapter II (non-uniqueness from finitely many projection directions), <https://doi.org/10.1137/1.9780898719284>.
