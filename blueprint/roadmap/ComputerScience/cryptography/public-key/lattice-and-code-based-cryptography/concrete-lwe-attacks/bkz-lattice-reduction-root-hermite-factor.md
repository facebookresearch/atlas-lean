# Aborted BKZ lattice reduction and the root Hermite factor bound

Aborted BKZ-$\beta$ lattice reduction on a $d$-dimensional full-rank lattice outputs in polynomially many SVP-oracle calls a basis whose first vector has norm at most $2 \gamma_\beta^{(d - 1)/(2(\beta - 1)) + 3/2} (\det \Lambda)^{1/d}$.

Let $\Lambda \subset \mathbb{R}^d$ be a full-rank lattice of dimension $d \ge 2$ with covolume $\det(\Lambda) > 0$ and initial basis $(b_1^{(0)}, \dots, b_d^{(0)})$, let $\beta$ be an integer block size with $2 \le \beta \le d$, and let $\gamma_\beta$ denote Hermite's constant in dimension $\beta$. Consider the aborted BKZ-$\beta$ algorithm (Hanrot–Pujol–Stehlé), which iteratively invokes an exact shortest-vector oracle on projected sublattices of rank at most $\beta$ interleaved with LLL size reduction for a prescribed tour budget.

**Theorem (Hanrot–Pujol–Stehlé).** Setting $M = \max_i \|b_i^{(0)}\|_2$, after $O((d^3 / \beta^2)(\log d + \log\log M))$ calls to a $\beta$-dimensional SVP oracle, the first output basis vector $b_1 \in \Lambda \setminus \{0\}$ satisfies

$$
\|b_1\|_2 \le 2 \gamma_\beta^{\frac{d - 1}{2(\beta - 1)} + \frac{3}{2}} (\det \Lambda)^{1/d}.
$$

Writing the asymptotic *root Hermite factor* as $\delta_\beta = \gamma_\beta^{1/(2(\beta - 1))}$, the shortened vector satisfies

$$
\|b_1\|_2 \le \mathrm{poly}(\beta) \cdot \delta_\beta^d (\det \Lambda)^{1/d},
$$

which underlies the concrete lattice-reduction quality bounds used in primal uSVP and dual distinguishing attacks on LWE.

## Proof sketch

Model the log-norms of the Gram–Schmidt vectors $\log \|\widetilde{b}_i\|_2$ after each BKZ tour as a discrete linear dynamical system driven by Minkowski's convex body theorem on every rank-$\beta$ projected block. Using the spectral gap of the associated stochastic transition matrix on the $d - 1$ log-norm differences, Hanrot–Pujol–Stehlé prove rapid convergence toward the stationary geometric profile, bounding $\log \|b_1\|_2 - \frac{1}{d}\log\det(\Lambda)$ by

$$
\left(\frac{d - 1}{2(\beta - 1)} + \frac{3}{2}\right) \log \gamma_\beta + \log 2.
$$

## Depends on

- [The block Korkine–Zolotarev (BKZ) reduction algorithm](../../../../algebraic-and-numerical-algorithms/lattice-basis-reduction/bkz-algorithm.md)
- [Root-Hermite factor and the geometric series assumption](../../../../algebraic-and-numerical-algorithms/lattice-basis-reduction/root-hermite-factor-and-geometric-series-assumption.md)
- [The Lenstra–Lenstra–Lovász algorithm](../../../../algebraic-and-numerical-algorithms/lattice-basis-reduction/the-lenstralenstralovasz-algorithm.md)

## Proof depends on

- [The block Korkine–Zolotarev (BKZ) reduction algorithm](../../../../algebraic-and-numerical-algorithms/lattice-basis-reduction/bkz-algorithm.md)
- [The Lenstra–Lenstra–Lovász algorithm](../../../../algebraic-and-numerical-algorithms/lattice-basis-reduction/the-lenstralenstralovasz-algorithm.md)
- [Minkowski's convex body theorem](../../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/minkowski-convex-body-theorem.md)
- [Gram–Schmidt diagonal identity](../../../../../LinearAlgebra/matrix-decompositions/inner-gram-schmidt-eq-norm-sq.md)

## Sources

- G. Hanrot, X. Pujol, and D. Stehlé, "Analyzing Blockwise Lattice Algorithms Using Dynamical Systems", *CRYPTO 2011*, LNCS 6841, Theorem 1 ([DOI 10.1007/978-3-642-22792-9_25](https://doi.org/10.1007/978-3-642-22792-9_25)).
