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
- [Gaussian sampling model for phase retrieval](gaussian-phase-retrieval-sampling.md)

## Proof depends on


- [Wirtinger flow objective and complex gradient](wirtinger-flow-objective-and-gradient.md)
- [Phase retrieval problem and quotient metric](../phase-retrieval/phase-retrieval-problem-and-quotient-metric.md)
- [Weyl's perturbation inequality](../../operator-theory/eigenvalue-inequalities/weyl-s-eigenvalue-inequalities/weyl-eigenvalue-perturbation-le.md)
- [Intensity-weighted moment of a complex Gaussian vector](complex-gaussian-weighted-moment.md)
- [Leading eigenvector overlap from a diagonal comparison](spectral-overlap-from-diagonal-error.md)

## Expansion

- Establish the real Gaussian population identity $\mathbb E[Y]=\|x_0\|_2^2 I_n+2x_0x_0^*$ and its eigengap for $n\ge 2$. In the complex case, rescale the linked moment identity to the target convention, which gives $\mathbb E[Y]=\|x_0\|_2^2 I_n+x_0x_0^*$.
- Establish operator-norm concentration for the intensity-weighted matrix $Y$ about its population mean. For complex Gaussian measurements, Lemma 7.4 and Corollary 7.6 of Candès, Li, and Soltanolkotabi give $\|Y-\mathbb E[Y]\|_{\mathrm{op}}\le\delta\|x_0\|_2^2$ for $m\ge c(\delta)n\log n$, with probability at least $1-10e^{-\gamma n}-8/n^2$: apply the corollary to the normalized signal, take the supremum of the absolute quadratic form over unit vectors, and rescale. The corresponding real Gaussian weighted estimate at this sample size requires a separate source. Lemma 7.8 bounds the unweighted covariance, not the weighted matrix.
- Apply the population eigengap to control the leading unit eigenvector in each model, using the linked overlap comparison after rotation and scaling in the complex case. Convert the overlap estimate to Euclidean distance up to sign or phase.
- Control $m^{-1}\sum_{j=1}^m y_j$ as an estimate of $\|x_0\|_2^2$. In the complex Gaussian model, Lemma 7.8, equation (7.9), of Candès, Li, and Soltanolkotabi gives this estimate by taking $h=x_0$; see also the initialization argument in §7.8. Justify the real norm estimate as well, then combine the rescaling and direction errors in both models to obtain the stated $1/8$ bound and account for the failure probability $10e^{-\gamma n}+8/n^2$.

## Sources

- E. J. Candès, X. Li, and M. Soltanolkotabi, *Phase retrieval via Wirtinger flow: Theory and algorithms*, IEEE Trans. Inform. Theory 61 (2015), 1985–2007, §3.1 and Lemma 7.8, [doi:10.1109/TIT.2015.2399924](https://doi.org/10.1109/TIT.2015.2399924).
- P. Netrapalli, P. Jain, and S. Sanghavi, *Phase retrieval using alternating minimization*, IEEE Trans. Signal Process. 63 (2015), 4814–4826, Proposition 4.1, [doi:10.1109/TSP.2015.2448516](https://doi.org/10.1109/TSP.2015.2448516).
