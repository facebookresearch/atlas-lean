# Glivenko–Cantelli theorem

This page concerns an independent sample of a continuous phenotype. It asks how the empirical distribution function of the sample behaves, compared with the true distribution function, as the sample size grows.

Let $W_1, W_2, \dots$ be random variables on a probability space $(\Omega, \mathcal{F}, P)$, observations of a continuous phenotype. Let $F_W$ be their common continuous distribution function, $F_W(w) = P(W_i \le w)$. For each sample size $n$, let $F_n$ be the empirical distribution function of $W_1, \dots, W_n$, $F_n(w) = \frac{1}{n} \#\{i \le n : W_i \le w\}$.

**Theorem.** If the $W_i$ are independent with a common continuous distribution function $F_W$, then the empirical distribution function $F_n$ converges uniformly to $F_W$ almost surely: with probability one, $\sup_{w \in \mathbb{R}} |F_n(w) - F_W(w)| \to 0$ as $n \to \infty$.

## Sources

- Z. R. McCaw, J. M. Lane, R. Saxena, S. Redline and X. Lin, "Operating characteristics of the rank-based inverse normal transformation for quantitative trait analysis in genome-wide association studies", Biometrics 76 (2020), <https://doi.org/10.1111/biom.13214> (PMC8643141); preprint version <https://doi.org/10.1101/635706>, section 2.3.
