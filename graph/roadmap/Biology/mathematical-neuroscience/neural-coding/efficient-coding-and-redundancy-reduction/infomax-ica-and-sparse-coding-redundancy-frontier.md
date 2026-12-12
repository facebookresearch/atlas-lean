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

1. Establish the change-of-variables differential entropy identity $h(Z) = h(Y) + \sum_{i=1}^N \mathbb{E}[\ln q_i(Y_i)]$ for $Z_i = g_i(Y_i)$ and $Y = W X$.
2. Rewrite $-h(Y) - \sum_i \mathbb{E}[\ln q_i(Y_i)]$ as $D_{\mathrm{KL}}(p_Y \,\|\, \prod_i q_i)$ and split it into total correlation $R(Y)$ plus marginal KL mismatches.
3. Derive the natural-gradient (Amari) Infomax update $\Delta W \propto (I + \psi(Y) Y^\top) W$ with componentwise score $\psi_i(y) = (\ln q_i)'(y)$, and state identifiability conditions for non-Gaussian independent sources (Comon's theorem).
4. Connect overcomplete sparse coding (Olshausen–Field) with dictionary size $M > N$ as MAP/variational inference under a super-Gaussian factorial prior.

## Sources

- A. J. Bell and T. J. Sejnowski, "An information-maximization approach to blind separation and blind deconvolution," *Neural Computation* 7(6) (1995), 1129–1159. <https://doi.org/10.1162/neco.1995.7.6.1129>
- J.-F. Cardoso, "Infomax and maximum likelihood for blind source separation," *IEEE Signal Processing Letters* 4(4) (1997), 112–114. <https://doi.org/10.1109/97.566704>
- S.-i. Amari, "Natural gradient works efficiently in learning," *Neural Computation* 10(2) (1998), 251–276. <https://doi.org/10.1162/089976698300017746>
- P. Comon, "Independent component analysis, a new concept?," *Signal Processing* 36(3) (1994), 287–314. <https://doi.org/10.1016/0165-1684(94)90029-9>
- B. A. Olshausen and D. J. Field, "Emergence of simple-cell receptive field properties by learning a sparse code for natural images," *Nature* 381 (1996), 607–609. <https://doi.org/10.1038/381607a0>
