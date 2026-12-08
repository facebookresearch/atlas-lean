# Spectral initialization for phase retrieval

For independent Gaussian measurements with $m \ge c_0 n \log n$, the leading eigenvector of the intensity-weighted empirical covariance matrix $Y = \frac{1}{m} \sum_{j=1}^m y_j a_j a_j^*$ (rescaled to the estimated signal norm) lands inside any prescribed relative neighborhood $\delta \|x_0\|_2$ of the true signal up to global phase with high probability.

Let $x_0 \in \mathbb{K}^n \setminus \{0\}$ ($\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$), let $a_1, \dots, a_m \in \mathbb{K}^n$ be independent standard Gaussian vectors ($a_j \sim \mathcal{N}(0, I_n)$ for $\mathbb{R}$, or $a_j \sim \mathcal{N}(0, \frac{1}{2} I_n) + i\mathcal{N}(0, \frac{1}{2} I_n)$ for $\mathbb{C}$), and let $y_j = |\langle a_j, x_0 \rangle|^2$. Form the Hermitian spectral matrix

$$
Y = \frac{1}{m} \sum_{j=1}^m y_j\,a_j a_j^*,
$$

whose expectation is $\mathbb{E}[Y] = \|x_0\|_2^2 I_n + c_{\mathbb{K}} x_0 x_0^*$ (with $c_{\mathbb{R}} = 2$ and $c_{\mathbb{C}} = 1$), so $x_0 / \|x_0\|_2$ is the unique leading eigenvector of $\mathbb{E}[Y]$ with spectral gap $c_{\mathbb{K}} \|x_0\|_2^2$. Let $z_0$ be a leading eigenvector of $Y$ scaled to satisfy $\|z_0\|_2^2 = \frac{1}{m} \sum_{j=1}^m y_j$.

For every relative accuracy $\delta \in (0, 1)$, there exist constants $c_0(\delta), c_1, \gamma > 0$ such that whenever $m \ge c_0(\delta)\,n \log n$,

$$
d_{\sim}(z_0, x_0) = \inf_{|\alpha| = 1} \|z_0 - \alpha x_0\|_2 \le \delta\,\|x_0\|_2
$$

with probability at least $1 - c_1 n^{-2} - e^{-\gamma m}$.

## Expansion

Decomposing this spectral-initialization guarantee into elementary steps requires: (i) exact fourth-moment evaluation confirming $\mathbb{E}[|\langle a_j, x_0 \rangle|^2 a_j a_j^*] = \|x_0\|_2^2 I_n + c_{\mathbb{K}} x_0 x_0^*$; (ii) sub-exponential / heavy-tailed matrix concentration (splitting into $|\langle a_j, x_0 \rangle|$ and orthogonal components) showing $\|Y - \mathbb{E}[Y]\|_{\mathrm{op}} \le \eta \|x_0\|_2^2$ when $m \ge c_0 n \log n$; (iii) concentration of the empirical energy $\frac{1}{m} \sum_j y_j$ around $\|x_0\|_2^2$; and (iv) Davis–Kahan $\sin\Theta$ eigenvector perturbation converting the spectral-norm error into the quotient-metric bound $d_\sim(z_0, x_0) \le \delta \|x_0\|_2$.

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
