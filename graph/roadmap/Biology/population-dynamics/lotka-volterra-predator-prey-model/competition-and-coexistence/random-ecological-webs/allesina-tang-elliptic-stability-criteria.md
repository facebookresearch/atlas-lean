# Allesina–Tang elliptic-law stability criteria for structured webs

Introducing pairwise correlation $\rho = \operatorname{Corr}(A_{ij}, A_{ji}) \in [-1, 1]$ between reciprocal ecological interactions deforms May's circular eigenvalue disk into an ellipse with horizontal semi-axis $(1 + \rho)\sigma\sqrt{S C}$, showing that predator–prey antisymmetry ($\rho < 0$) stabilizes ecological webs while mutualism or competition ($\rho > 0$) destabilizes them.

**Setting.** Let $M_S = -d I_S + A_S$ be the pairwise-correlated random ecological community matrix with fixed $d > 0$, fixed $C \in (0, 1]$, and off-diagonal pairs $(A_{ij}, A_{ji}) = \sigma\sqrt{C}\,(\xi_{ij}, \xi_{ji})$ ($i < j$) drawn i.i.d. from a fixed zero-mean bivariate atom distribution with unit marginal variances, finite fourth moments, and pairwise correlation $\rho = \mathbb{E}[\xi_{ij} \xi_{ji}] \in (-1, 1)$, scaled so $r = \sigma\sqrt{S C} > 0$ stays fixed as $S \to \infty$.

**Theorem (Elliptic-law ecological stability criterion).**

1. **Elliptic bulk limit:** As $S \to \infty$, the empirical spectral distribution of $r^{-1} A_S$ converges weakly in probability to the uniform probability measure on the ellipse

$$\mathcal{E}_\rho = \left\{x + i y \in \mathbb{C} : \frac{x^2}{(1 + \rho)^2} + \frac{y^2}{(1 - \rho)^2} \le 1\right\}.$$



2. **Correlated stability threshold:** Under edge regularity (no outlier eigenvalues outside $\mathcal{E}_\rho$), the rightmost real part of the spectrum of $M_S$ converges in probability to $-d + (1 + \rho)\sigma\sqrt{S C}$, so local stability requires

$$(1 + \rho)\, \sigma\sqrt{S C} < d.$$

Hence predator–prey antisymmetry ($\rho < 0$) strictly raises the maximum stable diversity $S$ relative to May's $\rho = 0$ bound, whereas symmetric competition or mutualism ($\rho > 0$) strictly lowers it.

## Depends on

- [May's random ecological community matrix ensemble](may-random-community-matrix-model.md)
- [May's stability–complexity criterion via the circular law](may-stability-complexity-criterion.md)

## Proof depends on

- [May's random ecological community matrix ensemble](may-random-community-matrix-model.md)
- [May's stability–complexity criterion via the circular law](may-stability-complexity-criterion.md)
- [Reciprocal correlation of signed half-normal interaction pairs](signed-half-normal-reciprocal-correlation.md)
- [Distance bound for an independent-entry random vector](elliptic-law-random-vector-distance-bound.md)

## Expansion


The signed half-normal pair calculation establishes the opposite correlations of the predator–prey ensemble and the centered competition–mutualism mixture. Pure competition and pure mutualism in the same construction have nonzero off-diagonal means; see [Outlier eigenvalue of random community matrices with nonzero mean interaction](nonzero-mean-outlier-eigenvalue-in-random-webs.md). The random-vector distance bound supplies one ingredient in the small-singular-value argument for the bulk law. The remaining steps are to establish the elliptic bulk limit and provide a separate no-outlier estimate at the right edge; weak convergence of the empirical spectral distribution alone does not control that edge.

## Sources

- H. J. Sommers, A. Crisanti, H. Sompolinsky, and Y. Stein, "Spectrum of Large Random Asymmetric Matrices", *Physical Review Letters* 60(19) (1988), 1895–1898. <https://doi.org/10.1103/physrevlett.60.1895>
- S. Allesina and S. Tang, "Stability criteria for complex ecosystems", *Nature* 483 (2012), 205–208, Table 1 and Supplementary Information. <https://doi.org/10.1038/nature10832>
- H. H. Nguyen and S. O'Rourke, "The Elliptic Law", *International Mathematics Research Notices* 2015(17) (2015), 7620–7689, Theorem 1.5. <https://doi.org/10.1093/imrn/rnu174>
