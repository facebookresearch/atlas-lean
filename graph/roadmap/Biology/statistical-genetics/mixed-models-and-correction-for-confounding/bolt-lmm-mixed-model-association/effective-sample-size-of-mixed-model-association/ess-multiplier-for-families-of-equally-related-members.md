# Effective sample size multiplier for families of equally related members

Consider a positive finite number $N$ of individuals arranged in a nonempty finite set of families of $s \ge 2$ members, where every pair within a family has relatedness $r \in [0, 1)$ and members of different families are unrelated, so the kinship matrix is block diagonal with blocks $K_s = (1 - r) I_s + r J_s$ ($J_s$ the all-ones matrix). Here $N$ is $s$ times the number of families. Let the trait covariance be $\Sigma_y = \sigma_a^2 K + \sigma_r^2 I$ and the genotype covariance $\Sigma_w = K$. Take $\sigma_a,\sigma_r \in \mathbb R$ with $\sigma_a^2+\sigma_r^2>0$. Then the trace approximation $\gamma_\beta=\operatorname{tr}(\Sigma_y^{-1}K)/N$ of the LMM effective sample size multiplier is

$$\gamma_\beta = \frac{1}{s}\left(\frac{rs + 1 - r}{(rs + 1 - r)\,\sigma_a^2 + \sigma_r^2} + \frac{(s - 1)(1 - r)}{(1 - r)\,\sigma_a^2 + \sigma_r^2}\right).$$

For any random genotype vector $W$ on a probability space with square-integrable, mean-zero coordinates and covariance $K$, this trace approximation also equals the expected benchmark multiplier $\mathbb E[1/(N\,v_{\mathrm{GLS}}(\Sigma_y,W))]$, where $v_{\mathrm{GLS}}$ is the existing one-column GLS sampling variance.

## Sources

- A. Ziyatdinov, J. Kim, D. Prokopenko, F. Privé, F. Laporte, P.-R. Loh, P. Kraft and H. Aschard, "Estimating the effective sample size in association studies of quantitative traits", *G3: Genes, Genomes, Genetics* (2021), jkab057, Results Eqs. (28) and (31), <https://doi.org/10.1093/g3journal/jkab057> (PMC8495748).
