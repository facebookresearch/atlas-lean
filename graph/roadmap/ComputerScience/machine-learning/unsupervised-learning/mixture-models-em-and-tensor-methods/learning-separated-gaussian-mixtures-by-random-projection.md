# Dasgupta's polynomial-time learning of separated Gaussian mixtures

Mixtures of $k$ approximately spherical Gaussians whose means are separated by a constant multiple of $\sqrt d$ times the scale can be learned in polynomial time by random projection and clustering.

**Theorem (Dasgupta; Vempala–Wang).** Let $X$ be drawn from a mixture $\sum_{i=1}^kw_iN(\mu_i,\Sigma_i)$ in $\mathbb R^d$ with weights $w_i\ge w_{\min}>0$ and covariances of bounded eccentricity. Call the mixture $c$-separated if $\|\mu_i-\mu_j\|\ge c\sqrt{d\,\max(\lambda_{\max}(\Sigma_i),\lambda_{\max}(\Sigma_j))}$ for all $i\ne j$.

1. (Dasgupta) For $c>1/2$, an algorithm that randomly projects to $O(\log k)$ dimensions, clusters there and lifts back recovers all means with high probability, to any desired accuracy relative to the largest standard deviation of the components, in time polynomial in $d$, $k$, $1/w_{\min}$ and the inverse accuracy.
2. (Vempala–Wang) For mixtures of spherical Gaussians, projecting onto the span of the top $k$ principal components preserves inter-mean distances without increasing the within-component spread (for $d\le k$ nothing changes), and a separation of order $(k\log(d/w_{\min}))^{1/4}$ times the largest standard deviation suffices for polynomial-time learning.

## Expansion

Show that random projection to $O(\log k)$ dimensions approximately preserves pairwise mean distances (Johnson–Lindenstrauss) while making each projected component more spherical, so the $c\sqrt d$ separation becomes a constant separation in low dimension. Cluster the projected sample by single-linkage-type rules, map clusters back and estimate the means by averaging. The averages are accurate only if almost all points are assigned to their own component. If the components overlap, they are biased: for two components with equal weights, variance $1$ and means $\pm0.3$ in dimension one, which is allowed by $c>1/2$, splitting the sample at $0$ and averaging gives $\pm\mathbb E|N(0.3,1)|$ in the limit. So say for which dimensions and separations the assignments are correct, or how the bias is removed. Projecting one point costs $O(d\log k)$ operations, which is linear in $d$. The whole running time isn't linear in $d$ for an accuracy relative to the standard deviation: already for one component $N(\mu,\sigma^2I)$ an error of $\varepsilon\sigma$ in the mean needs a number of samples of order $d/\varepsilon^2$. For the spectral version, show that the population second moment is a multiple of the identity plus the second moment of the means, also when the spherical variances differ, so that its top-$k$ principal subspace contains the means; the subspace computed from a sample only approximates it.

## Depends on

- [Johnson–Lindenstrauss lemma](../../../../Geometry/metric-geometry/metric-embeddings/johnson-lindenstrauss.md)

## Proof depends on

- [Johnson–Lindenstrauss lemma](../../../../Geometry/metric-geometry/metric-embeddings/johnson-lindenstrauss.md)

## Sources

- S. Dasgupta, *Learning mixtures of Gaussians*, Proceedings of the 40th Annual Symposium on Foundations of Computer Science (1999), main theorem. <https://doi.org/10.1109/SFFCS.1999.814639>
- S. Vempala and G. Wang, *A spectral algorithm for learning mixture models*, Journal of Computer and System Sciences 68(4) (2004), main theorem. <https://doi.org/10.1016/S0022-0000(03)00180-6>
