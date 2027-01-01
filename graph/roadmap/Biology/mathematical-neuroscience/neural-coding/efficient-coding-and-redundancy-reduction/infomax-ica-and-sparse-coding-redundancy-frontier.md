# Equivalence of Bell–Sejnowski Infomax, independent component analysis, and redundancy reduction

For a noiseless invertible linear sensory transform followed by componentwise cumulative distribution nonlinearities, maximizing output differential entropy is equivalent to minimizing the Kullback–Leibler divergence from the linear responses to a factorial prior.

**Theorem.** Let $X$ be an $\mathbb{R}^N$-valued continuous random stimulus with finite differential entropy $h(X)$, let $W \in \mathrm{GL}_N(\mathbb{R})$ be an invertible filter matrix with $Y = W X$, and let $Z_i = g_i(Y_i)$ where each $g_i : \mathbb{R} \to (0, 1)$ is the $C^1$ cumulative distribution function of a reference density $q_i = g_i' > 0$. Then the output differential entropy $h(Z)$ satisfies the exact identity

$$
h(Z) = -D_{\mathrm{KL}}\!\left(p_Y \,\Big\|\, \prod_{i=1}^N q_i\right) = -R(Y) - \sum_{i=1}^N D_{\mathrm{KL}}(p_{Y_i} \,\|\, q_i),
$$

whenever the entropies and log-density expectations are finite. Hence maximizing $h(Z)$ over $W$ (Bell–Sejnowski Infomax) coincides with maximum-likelihood independent component analysis under the factorial prior $\prod_{i=1}^N q_i$, and reduces to exact redundancy minimization $\min_W R(W X)$ when each $q_i$ is adapted to match the $W$-dependent marginal density $p_{Y_i}$.

## Depends on

- [Total correlation (Barlow redundancy) of a neural population response](barlow-redundancy-reduction-and-factorial-code.md)
- [Laughlin histogram-equalization theorem for optimal noiseless neural coding](laughlin-histogram-equalization-optimal-nonlinearity.md)

## Proof depends on

- [Total correlation (Barlow redundancy) of a neural population response](barlow-redundancy-reduction-and-factorial-code.md)
- [Laughlin histogram-equalization theorem for optimal noiseless neural coding](laughlin-histogram-equalization-optimal-nonlinearity.md)

## Expansion

1. Prove the componentwise change-of-variables identity $h(Z)=h(Y)+\sum_{i=1}^N\mathbb E[\ln q_i(Y_i)]$ for $Y=WX$ and $Z_i=g_i(Y_i)$.
2. Identify $-h(Y)-\sum_{i=1}^N\mathbb E[\ln q_i(Y_i)]$ with the KL divergence from $p_Y$ to $\prod_{i=1}^N q_i$, and prove its decomposition into total correlation and the sum of the marginal KL mismatches.
3. The [natural-gradient Infomax update](../../../../InformationTheory/signal-processing/blind-source-separation-and-ica/natural-gradient-infomax-update.md) covers the Amari update. The [contrast](ica-contrast.md) and [discriminating contrast](discriminating-ica-contrast.md) definitions set up Comon’s identifiability result. Establish the independent-linear-forms step and use it to prove noiseless identifiability up to permutation and nonzero rescaling when at most one source is Gaussian.
4. The [factorial-prior MAP objective](factorial-prior-sparse-coding-map.md) covers overcomplete dictionaries with $M>N$, including the super-Gaussian Laplace prior. Establish the variational connection under a super-Gaussian factorial prior for the original Olshausen–Field formulation.

## Sources

- A. J. Bell and T. J. Sejnowski, "An information-maximization approach to blind separation and blind deconvolution," *Neural Computation* 7(6) (1995), 1129–1159. <https://doi.org/10.1162/neco.1995.7.6.1129>
- J.-F. Cardoso, "Infomax and maximum likelihood for blind source separation," *IEEE Signal Processing Letters* 4(4) (1997), 112–114. <https://doi.org/10.1109/97.566704>
- S.-i. Amari, "Natural gradient works efficiently in learning," *Neural Computation* 10(2) (1998), 251–276. <https://doi.org/10.1162/089976698300017746>
- P. Comon, "Independent component analysis, a new concept?," *Signal Processing* 36(3) (1994), 287–314. <https://doi.org/10.1016/0165-1684(94)90029-9>
- B. A. Olshausen and D. J. Field, "Emergence of simple-cell receptive field properties by learning a sparse code for natural images," *Nature* 381 (1996), 607–609. <https://doi.org/10.1038/381607a0>
