# Second moment determines linear decodability

How well can a linear read-out recover a feature of the experimental conditions from the activity of many measurement channels? This page relates that question to the second-moment matrix of the activity profiles of the channels, when the noise is isotropic.

Let $U \in \mathbb{R}^{K \times P}$ hold the true activity of $P \ge 1$ measurement channels in $K$ experimental conditions, so that row $u_{i,\cdot}$ is the activity pattern of condition $i$ and column $u_{\cdot,j}$ is the activity profile of channel $j$. The second-moment matrix of the activity profiles is

$$
G = \frac{1}{P}\sum_{j=1}^{P} u_{\cdot,j}\, u_{\cdot,j}^{\mathsf T} = \frac{U U^{\mathsf T}}{P}.
$$

For a feature $f \in \mathbb{R}^K$ (one value per condition) the linear read-out of condition $i$ with weights $v \in \mathbb{R}^P$ is $\hat f_i = u_{i,\cdot} v$. The noise on the measured activity is isotropic: its covariance is a constant multiple of the identity (or the data are adequately pre-whitened). The quality of the best linear read-out of $f$ is the maximum, over non-zero read-out vectors $v$, of the ratio $v^{\mathsf T} U^{\mathsf T} f f^{\mathsf T} U v / v^{\mathsf T} v$; this maximum is the largest eigenvalue of $U^{\mathsf T} f f^{\mathsf T} U$, and a maximizing $v$ is a corresponding eigenvector.

**Theorem.** With isotropic noise, the best read-out maximizes $v^{\mathsf T} U^{\mathsf T} f f^{\mathsf T} U v / v^{\mathsf T} v$, and the maximum of this ratio over non-zero $v \in \mathbb{R}^P$ equals $f^{\mathsf T} U U^{\mathsf T} f = P\, f^{\mathsf T} G f$, so the quality of the best linear decoder of any feature is determined by $f^{\mathsf T} G f$ alone.

## Expansion

The matrix $U^{\mathsf T} f f^{\mathsf T} U$ is the outer product of the vector $U^{\mathsf T} f$ with itself. When $U^{\mathsf T} f \ne 0$ its only non-zero eigenvalue is $f^{\mathsf T} U U^{\mathsf T} f$, which is the cyclic-permutation identity of the page. When $U^{\mathsf T} f = 0$ (for example $f = 0$) it has no non-zero eigenvalue, the maximum ratio is $0$, and $P\, f^{\mathsf T} G f = 0$ as well.

The second moment discards which channel does what and where channels are located, keeping only the distribution of activity profiles. The theorem shows that this is exactly the information that determines linear decoding, and more generally decodability through the noise-normalized geometry.

## Sources

- J. Diedrichsen, N. Kriegeskorte, "Representational models: a common framework for understanding encoding, pattern-component, and representational-similarity analysis", PLoS Computational Biology 13(4) (2017) e1005508, Methods, section on the second moment and decodability, Eqs. (2)–(5), <https://doi.org/10.1371/journal.pcbi.1005508> (PMC5421820).
