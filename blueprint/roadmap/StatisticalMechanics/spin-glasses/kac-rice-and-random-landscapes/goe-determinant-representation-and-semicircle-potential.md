# GOE determinant representation and semicircle logarithmic potential

The expected absolute characteristic polynomial $\mathbb{E}[|\det(\tilde{M}_{N-1} - x I_{N-1})|]$ of a rescaled $\mathrm{GOE}^{N-1}$ matrix equals $\sqrt{2}\, \Gamma(N/2) N^{-N/2} e^{N x^2 / 2} f_{\lambda_k^N}(x)$ on the index-$k$ event, linking Kac–Rice determinants to $\mathrm{GOE}^N$ eigenvalue laws.

Let $N \ge 2$, and let $M_{N-1} \sim \mathrm{GOE}^{N-1}$ and $M_N \sim \mathrm{GOE}^N$ be real symmetric GOE matrices normalized so that $\operatorname{Var}((M_n)_{ij}) = (1 + \delta_{ij}) / (2n)$ (limiting semicircle support $[-\sqrt{2}, \sqrt{2}]$ with density $\rho_{\mathrm{sc}}(y) = \frac{1}{\pi}\sqrt{(2 - y^2)_+}$). Let $\lambda_0^N \le \lambda_1^N \le \dots \le \lambda_{N-1}^N$ be the ordered eigenvalues of $M_N$ and let $\rho_N(x) := \frac{1}{N} \sum_{k = 0}^{N - 1} f_{\lambda_k^N}(x)$ be the mean empirical spectral density of $M_N$ (satisfying $\int_{\mathbb{R}} \rho_N(x)\, dx = 1$).

**Lemma (Auffinger–Ben Arous–Černý, 2013, Lemma 3.3 and §4).**

1. (Exact Selberg / Vandermonde reduction to one-point density.) For every $N \ge 2$, $x \in \mathbb{R}$, and $k \in \{0, \dots, N - 1\}$, writing $\tilde{M}_{N-1} := \sqrt{\frac{N-1}{N}} M_{N-1}$,

$$
\mathbb{E}\Bigl[\bigl|\det(\tilde{M}_{N-1} - x I_{N-1})\bigr|\, \mathbf{1}\bigl\{i(\tilde{M}_{N-1} - x I_{N-1}) = k\bigr\}\Bigr]
= \sqrt{2}\, \Gamma(N/2)\, N^{-N/2}\, e^{N x^2 / 2}\, f_{\lambda_k^N}(x),
$$

where $f_{\lambda_k^N}(x)$ is the probability density of the $k$-th smallest eigenvalue $\lambda_k^N$ of $M_N \sim \mathrm{GOE}^N$. Summing over $k = 0, \dots, N - 1$ yields

$$
\mathbb{E}\Bigl[\bigl|\det(\tilde{M}_{N-1} - x I_{N-1})\bigr|\Bigr]
= N \sqrt{2}\, \Gamma(N/2)\, N^{-N/2}\, e^{N x^2 / 2}\, \rho_N(x).
$$

2. (Semicircle logarithmic potential and GOE edge rate function.) The logarithmic potential of the semicircle law $\rho_{\mathrm{sc}}(y) = \frac{1}{\pi}\sqrt{(2 - y^2)_+}$ on $[-\sqrt{2}, \sqrt{2}]$ has the exact closed form

$$
\Omega(x) := \int_{-\sqrt{2}}^{\sqrt{2}} \log|x - y|\, \rho_{\mathrm{sc}}(y)\, dy
= \begin{cases}
\dfrac{x^2}{2} - \dfrac{1}{2} - \dfrac{1}{2}\log 2, & |x| \le \sqrt{2}, \\[8pt]
\dfrac{x^2}{2} - \dfrac{1}{2} - \dfrac{1}{2}\log 2 - J_1(|x|), & |x| > \sqrt{2},
\end{cases}
$$

where $J_1(z) := \int_{\sqrt{2}}^{z} \sqrt{t^2 - 2}\, dt = \frac{1}{2} z \sqrt{z^2 - 2} - \log\bigl((z + \sqrt{z^2 - 2})/\sqrt{2}\bigr)$ for $z \ge \sqrt{2}$ is the Ben Arous–Dembo–Guionnet large-deviation rate function for the largest/smallest eigenvalue of $\mathrm{GOE}^N$ (i.e. $\lim_{N\to\infty} N^{-1} \log \mathbb{P}(\lambda_0^N \le -z) = -J_1(z)$ for $z \ge \sqrt{2}$, and $\lim_{N\to\infty} N^{-1} \log \mathbb{P}(\lambda_k^N \le -z) = -(k + 1) J_1(z)$ for every fixed $k \ge 0$).

## Depends on

- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md): joint eigenvalue density of $\mathrm{GOE}^N$ with Vandermonde factor $\prod_{i<j}|\lambda_i - \lambda_j|$
- [Semicircle distribution](../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/semicircle-law.md): Wigner semicircle distribution
- [Ben Arous–Guionnet large deviation principle](../../../Probability/large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-ldp.md): Ben Arous–Guionnet large deviation principle for the empirical spectral measure
- [The Ben Arous–Guionnet rate function](../../../Probability/large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-rate.md): logarithmic-energy rate function of the Gaussian $\beta$-ensemble

## Proof depends on

- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md): absorbing $|\det(\tilde{M}_{N-1} - x I_{N-1})| = \prod_{j=1}^{N-1}|\lambda_j - x|$ into the $N$-variable Vandermonde product of $\mathrm{GOE}^N$
- [Ben Arous–Guionnet large deviation principle](../../../Probability/large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-ldp.md): exponentially tight spectral-measure LDP governing the $k$-th eigenvalue rate $(k+1) J_1$

## Sources

- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, Lemma 3.3 and Theorem 2.11, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
- G. Ben Arous, A. Dembo, and A. Guionnet, "Aging of spherical spin glasses", *Probability Theory and Related Fields* 120 (2001), 1–67, Theorem 6.2, [doi:10.1007/PL00008774](https://doi.org/10.1007/PL00008774).
