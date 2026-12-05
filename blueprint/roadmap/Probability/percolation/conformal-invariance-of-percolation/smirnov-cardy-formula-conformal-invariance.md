# Smirnov's theorem: conformal invariance of critical planar percolation

For critical Bernoulli($1/2$) site percolation on the rescaled triangular lattice $\delta \mathbb{T}$, the probability of a black crossing between opposite boundary arcs of a Jordan quad $(D; a, b, c, d)$ converges as $\delta \downarrow 0$ to Cardy's formula.

Let $(D; a, b, c, d)$ be a bounded Jordan domain with four counterclockwise boundary points, and let $(D_\delta; a_\delta, b_\delta, c_\delta, d_\delta)$ be discrete hexagonal-tiling approximations inside $D$ on $\delta \mathbb{T}$ with marked boundary vertices converging to $(a, b, c, d)$ as prime ends as $\delta \downarrow 0$. Let $\mathbb{P}_\delta(\text{cross}_{ab \leftrightarrow cd})$ denote the probability under critical ($p = 1/2$) site percolation on $\delta \mathbb{T}$ that there is a path of black hexagons inside $D_\delta$ connecting the boundary arc $(a_\delta b_\delta)$ to the opposite boundary arc $(c_\delta d_\delta)$. Then

$$
\lim_{\delta \downarrow 0} \mathbb{P}_\delta(\text{cross}_{ab \leftrightarrow cd}) = \mathcal{C}(D; a, b, c, d),
$$

establishing conformal invariance of critical crossing probabilities.

## Depends on

- [Bxp triangular of square](../crossings/box-crossing-property-for-positively-associated/transferring-the-box-crossing-property-by-domina/bxp-triangular-of-square.md)
- [Critical site percolation on the triangular lattice and exploration interface](critical-site-percolation-triangular-lattice.md)
- [Cardy's conformal crossing formula in Carleson's coordinates](cardy-carleson-conformal-crossing-formula.md)

## Proof depends on

- [Bxp triangular of square](../crossings/box-crossing-property-for-positively-associated/transferring-the-box-crossing-property-by-domina/bxp-triangular-of-square.md)
- [Critical site percolation on the triangular lattice and exploration interface](critical-site-percolation-triangular-lattice.md)
- [Cardy's conformal crossing formula in Carleson's coordinates](cardy-carleson-conformal-crossing-formula.md)

## Expansion

Decompose Smirnov's proof into four verifiable stages:
1. **Color-switching observables $H_A^\delta, H_B^\delta, H_C^\delta$:** for an interior point $z \in D_\delta$, define $H_A^\delta(z)$ as the probability of a black simple path from arc $(ab)$ to arc $(ca)$ separating $z$ from arc $(bc)$ (so $H_A^\delta \to 1$ near $a$ and $0$ on $(bc)$), and prove Smirnov's exact discrete color-switching identity on every triangular face.
2. **Discrete Morera / Cauchy–Riemann equations:** sum the color-switching identity around contours to prove that $H_+^\delta = H_A^\delta + \tau H_B^\delta + \tau^2 H_C^\delta$ ($\tau = e^{2\pi i/3}$) has $O(\delta)$ discrete contour integrals.
3. **Equicontinuity from RSW bounds:** use Russo–Seymour–Welsh polynomial arm bounds (power-law decay of the one-arm event) to prove Hölder equicontinuity of $H_A^\delta, H_B^\delta, H_C^\delta$ up to the boundary.
4. **Boundary identification:** deduce by Morera's theorem and the maximum principle that every subsequential limit solves the unique holomorphic boundary problem, recovering Carleson's equilateral-triangle map $\Phi$.

## Sources

- S. Smirnov, *Critical percolation in the plane: conformal invariance, Cardy's formula, scaling limits*, C. R. Acad. Sci. Paris Sér. I Math. 333 (2001), 239–244, Theorem 1, [DOI](https://doi.org/10.1016/S0764-4442(01)01991-7).
- V. Beffara, *Cardy's formula on the triangular lattice, the easy way*, Fields Inst. Commun. 50, AMS (2007), 39–45.
