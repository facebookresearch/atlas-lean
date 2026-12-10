# Spectral initialization for phase retrieval

For independent Gaussian measurements with $m \ge c_0 n \log n$, the leading eigenvector of the intensity-weighted empirical covariance matrix $Y = \frac{1}{m} \sum_{j=1}^m y_j a_j a_j^*$ (rescaled to the estimated signal norm) lands within $\frac{1}{8}\|x_0\|_2$ of the true signal up to global phase with high probability.

Let $x_0 \in \mathbb{K}^n \setminus \{0\}$ ($\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$), let $a_1, \dots, a_m \in \mathbb{K}^n$ be independent standard Gaussian vectors ($a_j \sim \mathcal{N}(0, I_n)$ for $\mathbb{R}$, or $a_j \sim \mathcal{N}(0, \frac{1}{2} I_n) + i\mathcal{N}(0, \frac{1}{2} I_n)$ for $\mathbb{C}$), and let $y_j = |\langle a_j, x_0 \rangle|^2$. Form the Hermitian spectral matrix

$$
Y = \frac{1}{m} \sum_{j=1}^m y_j\,a_j a_j^*.
$$

Let $z_0$ be a leading eigenvector of $Y$ scaled to satisfy $\|z_0\|_2^2 = \frac{1}{m} \sum_{j=1}^m y_j$.

There exist constants $c_0, \gamma > 0$ such that whenever $m \ge c_0\, n \log n$,

$$
d_{\sim}(z_0, x_0) = \inf_{|\alpha| = 1} \|z_0 - \alpha x_0\|_2 \le \tfrac{1}{8}\,\|x_0\|_2
$$

with probability at least $1 - 10 e^{-\gamma n} - 8/n^2$.

## Depends on

- [Wirtinger flow objective and complex gradient](wirtinger-flow-objective-and-gradient.md)
- [Phase retrieval problem and quotient metric](../phase-retrieval/phase-retrieval-problem-and-quotient-metric.md)

## Proof depends on

- [Wirtinger flow objective and complex gradient](wirtinger-flow-objective-and-gradient.md)
- [Phase retrieval problem and quotient metric](../phase-retrieval/phase-retrieval-problem-and-quotient-metric.md)
- [Weyl's perturbation inequality](../../operator-theory/eigenvalue-inequalities/weyl-s-eigenvalue-inequalities/weyl-eigenvalue-perturbation-le.md)

## Sources

- E. J. Candès, X. Li, and M. Soltanolkotabi, *Phase retrieval via Wirtinger flow: Theory and algorithms*, IEEE Trans. Inform. Theory 61 (2015), 1985–2007, §3.1 and Lemma 7.8, [doi:10.1109/TIT.2015.2399924](https://doi.org/10.1109/TIT.2015.2399924).
- P. Netrapalli, P. Jain, and S. Sanghavi, *Phase retrieval using alternating minimization*, IEEE Trans. Signal Process. 63 (2015), 4814–4826, Proposition 4.1, [doi:10.1109/TSP.2015.2448516](https://doi.org/10.1109/TSP.2015.2448516).
