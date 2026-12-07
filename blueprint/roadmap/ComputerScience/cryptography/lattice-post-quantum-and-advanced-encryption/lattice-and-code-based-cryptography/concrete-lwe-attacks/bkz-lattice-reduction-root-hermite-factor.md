# Aborted BKZ lattice reduction and the root Hermite factor bound

Hanrot–Pujol–Stehlé's modified BKZ algorithm BKZ'-$\beta$, aborted after polynomially many calls to a $\beta$-dimensional HKZ-reduction algorithm, outputs on a $d$-dimensional full-rank lattice a basis whose first vector has norm at most $2 \nu_\beta^{(d - 1)/(2(\beta - 1)) + 3/2} (\det \Lambda)^{1/d}$, where $\nu_\beta = \max_{k \le \beta} \gamma_k$.

Let $\Lambda \subset \mathbb{R}^d$ be a full-rank lattice of dimension $d \ge 2$ with covolume $\det(\Lambda) > 0$ and initial basis $(b_1^{(0)}, \dots, b_d^{(0)})$, let $\beta$ be an integer block size with $2 \le \beta \le d$, let $\gamma_k$ denote Hermite's constant in dimension $k$, and set $\nu_\beta = \max_{k \le \beta} \gamma_k$. Consider Hanrot–Pujol–Stehlé's modified algorithm BKZ'-$\beta$ (Section 3, Algorithm 2): each tour HKZ-reduces the projected blocks $b_k, \dots, b_{k+\beta-1}$ for $k = 1, \dots, d - \beta + 1$, each of rank exactly $\beta$, and then size-reduces the basis; the algorithm is stopped at the end of a tour.

**Theorem (Hanrot–Pujol–Stehlé, Theorem 1).** After $O\bigl((d^3 / \beta^2)\bigl(\log d + \log\log(\max_i \|b_i^{(0)}\|_2 / (\det \Lambda)^{1/d})\bigr)\bigr)$ calls to a $\beta$-dimensional HKZ-reduction algorithm, the first basis vector $b_1 \in \Lambda \setminus \{0\}$ satisfies

$$
\|b_1\|_2 \le 2 \nu_\beta^{\frac{d - 1}{2(\beta - 1)} + \frac{3}{2}} (\det \Lambda)^{1/d}.
$$

## Proof sketch

Model the log-norms of the Gram–Schmidt vectors $\log \|\widetilde{b}_i\|_2$ after each BKZ tour as a discrete linear dynamical system driven by Minkowski's convex body theorem on every rank-$\beta$ projected block. Using the spectral gap of the associated stochastic transition matrix on the $d - 1$ log-norm differences, Hanrot–Pujol–Stehlé prove rapid convergence toward the stationary geometric profile, bounding $\log \|b_1\|_2 - \frac{1}{d}\log\det(\Lambda)$ by

$$
\left(\frac{d - 1}{2(\beta - 1)} + \frac{3}{2}\right) \log \nu_\beta + \log 2.
$$

## Remarks

BKZ' differs from the original [BKZ algorithm](../../../../algebraic-and-numerical-algorithms/algebraic-and-number-theoretic-algorithms/lattice-basis-reduction/bkz-algorithm.md), with LLL insertion, which Hanrot–Pujol–Stehlé do not analyse. As background, bounds of this shape underlie the concrete lattice-reduction quality estimates used in primal uSVP and dual distinguishing attacks on LWE.

## Depends on

- [Root-Hermite factor and the geometric series assumption](../../../../algebraic-and-numerical-algorithms/algebraic-and-number-theoretic-algorithms/lattice-basis-reduction/root-hermite-factor-and-geometric-series-assumption.md)
- [The Lenstra–Lenstra–Lovász algorithm](../../../../algebraic-and-numerical-algorithms/algebraic-and-number-theoretic-algorithms/lattice-basis-reduction/the-lenstralenstralovasz-algorithm.md)

## Proof depends on

- [The Lenstra–Lenstra–Lovász algorithm](../../../../algebraic-and-numerical-algorithms/algebraic-and-number-theoretic-algorithms/lattice-basis-reduction/the-lenstralenstralovasz-algorithm.md)
- [Minkowski's convex body theorem](../../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/minkowski-convex-body-theorem.md)
- [Gram–Schmidt diagonal identity](../../../../../LinearAlgebra/matrix-decompositions/inner-gram-schmidt-eq-norm-sq.md)

## Sources

- G. Hanrot, X. Pujol, and D. Stehlé, "Analyzing Blockwise Lattice Algorithms Using Dynamical Systems", *CRYPTO 2011*, LNCS 6841, Theorem 1 ([DOI 10.1007/978-3-642-22792-9_25](https://doi.org/10.1007/978-3-642-22792-9_25)).
