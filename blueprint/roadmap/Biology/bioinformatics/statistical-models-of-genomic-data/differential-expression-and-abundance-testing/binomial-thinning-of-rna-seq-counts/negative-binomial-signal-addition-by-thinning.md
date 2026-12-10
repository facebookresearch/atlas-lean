# Negative binomial signal addition by thinning

This page considers real RNA-seq counts that are negative binomial, or mixtures of negative binomials, with log-linear means and unknown effects. It asks what model the counts follow after binomial thinning with probabilities chosen from a known design, chosen coefficients and a random permutation of the samples.

A count is negative binomial with size $r > 0$ and mean $m \ge 0$ when it takes the value $k \in \mathbb{N}$ with probability $\frac{\Gamma(k+r)}{k!\,\Gamma(r)} \big(\frac{r}{r+m}\big)^r \big(\frac{m}{r+m}\big)^k$. A mixture of negative binomials is a law $\sum_j w_j\, \mathrm{NB}(r_j, m_j)$ with weights $w_j \ge 0$ that sum to $1$.

Let $Y = (y_{gn}) \in \mathbb{N}^{G \times N}$ be RNA-seq counts for $G$ genes in $N$ samples, where $y_{gn}$ has mean $2^{\theta_{gn}}$ and

$$\Theta = \mu 1_N^\top + B_1 X_1^\top + A Z^\top + \Omega.$$

Here $\theta_{gn}$ is the $(g,n)$ entry of the $G \times N$ matrix $\Theta$ of log2-means, and $^\top$ denotes the transpose. The vector $\mu \in \mathbb{R}^G$ holds gene intercepts, and $1_N$ is the length-$N$ vector of ones. The matrix $X_1 \in \mathbb{R}^{N \times P_1}$ holds arbitrary covariates with unknown coefficients $B_1 \in \mathbb{R}^{G \times P_1}$. The matrix $Z \in \mathbb{R}^{N \times K}$ holds unobserved confounders with unknown coefficients $A \in \mathbb{R}^{G \times K}$, and $\Omega \in \mathbb{R}^{G \times N}$ is unknown noise.

To add a known design $X_2 \in \mathbb{R}^{N \times P_2}$, $X_3 \in \mathbb{R}^{N \times P_3}$ with chosen coefficients $B_2 \in \mathbb{R}^{G \times P_2}$, $B_3 \in \mathbb{R}^{G \times P_3}$ and a random $N \times N$ permutation matrix $\Pi$ of the samples, set

$$Q = B_2 X_2^\top + B_3 X_3^\top \Pi^\top - e\, 1_N^\top,$$

with $e \in \mathbb{R}^G$ given by $e_g = \max_n \big(B_2X_2^\top + B_3X_3^\top\Pi^\top\big)_{gn}$ so that $Q \le 0$ entrywise. Write $q_{gn}$ for the $(g,n)$ entry of $Q$. Write $\tilde\Theta$ for the $G \times N$ matrix $\Theta + Q$, and write $\tilde\theta_{gn} = \theta_{gn} + q_{gn}$ for its $(g,n)$ entry.

**Proposition.** The same conclusion holds for negative binomial counts and for mixtures of negative binomials when the thinning acts on the mean: if each $y_{gn}$ is negative binomial, or a mixture of negative binomials, with mean $2^{\theta_{gn}}$, and $\tilde y_{gn} \mid y_{gn} \sim \mathrm{Binomial}\big(y_{gn},\, 2^{q_{gn}}\big)$, then $\tilde y_{gn}$ is negative binomial, or respectively a mixture of negative binomials, with mean $2^{\tilde\theta_{gn}}$, where

$$\tilde\Theta = \Theta + Q = (\mu - e)1_N^\top + B_1X_1^\top + B_2X_2^\top + B_3X_3^\top\Pi^\top + AZ^\top + \Omega,$$

so the thinned data follow the same model with exactly known added effects $B_2, B_3$ and a shifted intercept, while every unknown feature of the real data ($B_1$, $A$, $Z$, $\Omega$) is retained.

## Depends on

- [Negative binomial mass function with size and mean](../../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/negative-binomial/neg-binomial-real.md)

## Proof depends on

- [Thinning of a Poisson process](../../../../../Probability/point-processes/poisson-processes/thinning.md)
- [Binomial thinning of a Poisson count](binomial-thinning-of-a-poisson-count.md)

## Sources

- D. Gerard, "Data-based RNA-seq simulations by binomial thinning", BMC Bioinformatics 21 (2020), Supplementary Section S1.2 (Additional file 1), <https://doi.org/10.1186/s12859-020-3450-9>, PMCID: PMC7245910.
