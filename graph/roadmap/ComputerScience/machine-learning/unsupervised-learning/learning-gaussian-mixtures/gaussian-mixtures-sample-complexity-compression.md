# Near-optimal sample complexity of learning Gaussian mixtures via compression

Ashtiani, Ben-David, Harvey, Liaw, Mehrabian and Plan determined the sample complexity of learning mixtures of k Gaussians in d dimensions in total variation distance up to logarithmic factors, via a new technique of distribution compression schemes.

**Theorem (Ashtiani–Ben-David–Harvey–Liaw–Mehrabian–Plan, 2020).** For $k, d \ge 1$ let $\mathcal{G}_{k,d}$ be the class of mixtures $\sum_{i=1}^k w_iN(\mu_i, \Sigma_i)$ of $k$ Gaussians on $\mathbb{R}^d$ with positive definite covariance matrices $\Sigma_i$ and weights $w_i \ge 0$ summing to $1$. For $0 < \varepsilon < 1/2$ and $\delta \in (0, 1)$, there is an algorithm (not necessarily efficient) that, given $\tilde O\bigl(\frac{kd^2}{\varepsilon^2}\log\frac2\delta\bigr)$ i.i.d. samples from any $g \in \mathcal{G}_{k,d}$, outputs with probability at least $1 - \delta$ a distribution $\hat g$ with $d_{\mathrm{TV}}(g, \hat g) \le \varepsilon$; it is robust in the sense that, for samples from an arbitrary distribution $p$, it achieves $d_{\mathrm{TV}}(p, \hat g) \le 3\inf_{g \in \mathcal{G}_{k,d}}d_{\mathrm{TV}}(p, g) + \varepsilon$. (The confidence factor $\log(2/\delta)$ never vanishes: no learner using zero samples can succeed with uniform positive probability, since one fixed output cannot be $\varepsilon$-close to Gaussians with arbitrarily separated means.) Conversely, in the realizable setting (samples from a member of $\mathcal{G}_{k,d}$), for $\varepsilon$ below a suitable absolute constant, every learner for $\mathcal{G}_{k,d}$ with success probability $2/3$ needs $\tilde\Omega(kd^2/\varepsilon^2)$ samples. For axis-aligned Gaussians the corresponding bounds are $\tilde\Theta(kd/\varepsilon^2)$.

## Expansion

A class admits $(\tau, t, m)$-compression if, from $m$ samples of any member, one can select $\tau$ of them and add $t$ bits so that a fixed decoder outputs a distribution within $\varepsilon$ in total variation. Compression implies learnability with $\tilde O\bigl((\tau + t)/\varepsilon^2 + m\bigr)$ samples, via a tournament over all decodings of subsets of a sample that also pays the $m$ samples used for compression; compression of a class transfers to $k$-mixtures with $\tau$ and $t$ multiplied by $k$. The key lemma compresses a single nondegenerate Gaussian in $\mathbb{R}^d$ with $\tau = O(d)$ samples and $t = \tilde O(d^2)$ bits: about $d$ samples span the space and approximate the covariance up to a bounded transformation, and $\tilde O(d^2)$ bits encode the correction to accuracy $\varepsilon$. The lower bound is a Fano-type argument over a packing of mixtures of nearly isotropic Gaussians.

Key unstated prerequisites needed before this node is ready for formalization:

- Distribution compression schemes and the reduction from compression to learning via a tournament.
- Compression of a nondegenerate Gaussian with $O(d)$ samples and $\tilde O(d^2)$ bits.
- Fano-type lower bounds over packings of Gaussian mixtures.

## Depends on

- [Labelled sample compression scheme](../../pac-learning/sample-compression-schemes/labelled-sample-compression-scheme.md)

## Proof depends on

- [Labelled sample compression scheme](../../pac-learning/sample-compression-schemes/labelled-sample-compression-scheme.md)
- [Hardness of density estimation for Gaussian mixtures](../../cryptographic-hardness-of-learning/hardness-of-density-estimation-for-gaussian-mixtures.md)

## Sources

- H. Ashtiani, S. Ben-David, N. J. A. Harvey, C. Liaw, A. Mehrabian and Y. Plan, "Near-optimal sample complexity bounds for robust learning of Gaussian mixtures via compression schemes", Journal of the ACM 67(6) (2020), Article 32, [doi:10.1145/3417994](https://doi.org/10.1145/3417994) (main upper and lower bounds and the compression framework).
