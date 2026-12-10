# Poisson signal addition by binomial thinning

This page considers real RNA-seq counts that follow a Poisson log-linear model with unknown effects. It asks what model the counts follow after each count is binomially thinned with probabilities chosen from a known design, a chosen set of coefficients and a random permutation of the samples.

Let $Y = (y_{gn}) \in \mathbb{N}^{G \times N}$ be RNA-seq counts for $G$ genes in $N$ samples, assumed to satisfy

$$y_{gn} \sim \mathrm{Poisson}\big(2^{\theta_{gn}}\big), \qquad \Theta = \mu 1_N^\top + B_1 X_1^\top + A Z^\top + \Omega.$$

Here $\theta_{gn}$ is the $(g,n)$ entry of the $G \times N$ matrix $\Theta$ of log2-means, and $^\top$ denotes the transpose. The vector $\mu \in \mathbb{R}^G$ holds gene intercepts, and $1_N$ is the length-$N$ vector of ones. The matrix $X_1 \in \mathbb{R}^{N \times P_1}$ holds arbitrary covariates with unknown coefficients $B_1 \in \mathbb{R}^{G \times P_1}$. The matrix $Z \in \mathbb{R}^{N \times K}$ holds unobserved confounders with unknown coefficients $A \in \mathbb{R}^{G \times K}$, and $\Omega \in \mathbb{R}^{G \times N}$ is unknown noise.

To add a known design $X_2 \in \mathbb{R}^{N \times P_2}$, $X_3 \in \mathbb{R}^{N \times P_3}$ with chosen coefficients $B_2 \in \mathbb{R}^{G \times P_2}$, $B_3 \in \mathbb{R}^{G \times P_3}$ and a random $N \times N$ permutation matrix $\Pi$ of the samples (whose law controls the correlation between $\Pi X_3$ and $Z$), set

$$Q = B_2 X_2^\top + B_3 X_3^\top \Pi^\top - e\, 1_N^\top,$$

with $e \in \mathbb{R}^G$ given by $e_g = \max_n \big(B_2X_2^\top + B_3X_3^\top\Pi^\top\big)_{gn}$ so that $Q \le 0$ entrywise. Write $q_{gn}$ for the $(g,n)$ entry of $Q$, and draw

$$\tilde y_{gn} \mid y_{gn} \sim \mathrm{Binomial}\big(y_{gn},\, 2^{q_{gn}}\big).$$

Write $\tilde\Theta$ for the $G \times N$ matrix $\Theta + Q$, and write $\tilde\theta_{gn} = \theta_{gn} + q_{gn}$ for its $(g,n)$ entry.

**Proposition.** Then $\tilde y_{gn} \sim \mathrm{Poisson}(2^{\tilde\theta_{gn}})$ with

$$\tilde\Theta = \Theta + Q = (\mu - e)1_N^\top + B_1X_1^\top + B_2X_2^\top + B_3X_3^\top\Pi^\top + AZ^\top + \Omega,$$

so the thinned data follow the same model with exactly known added effects $B_2, B_3$ and a shifted intercept, while every unknown feature of the real data ($B_1$, $A$, $Z$, $\Omega$) is retained.

## Depends on

None.

## Proof depends on

- [Binomial thinning of a Poisson count](binomial-thinning-of-a-poisson-count.md)

## Expansion

By the lemma, $\tilde y_{gn}$ is Poisson with mean $2^{\theta_{gn}} 2^{q_{gn}} = 2^{\theta_{gn} + q_{gn}}$, which is the log-linear addition. Taking $\Pi$ uniform makes the added signal independent of hidden confounders. Choosing $\Pi$ to correlate $\Pi X_3$ with estimated surrogate variables makes confounder adjustment harder in a controlled way. Special cases evaluate two-group differential expression ($\tilde\Theta = \tilde\mu 1_N^\top + b x^\top\Pi^\top + \Omega$), library-size normalization (adding $1_G x^\top$ terms) and factor analysis (recovering $\Pi X_3$ among estimated factors).

## Sources

- D. Gerard, "Data-based RNA-seq simulations by binomial thinning", BMC Bioinformatics 21 (2020), Procedure 1 and Eqs. (12)–(15), <https://doi.org/10.1186/s12859-020-3450-9>, PMCID: PMC7245910.
