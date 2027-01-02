# Characterization of universal kernels

A continuous kernel is universal, its RKHS dense in continuous functions on every compact set, iff its features span a dense subspace; translation-invariant kernels are universal iff their spectral measure's support is a uniqueness set.

Let $X$ be a Hausdorff space, $K$ a continuous positive semidefinite kernel on $X$, and for compact $Z \subseteq X$ let $\mathcal{K}(Z)$ be the uniform closure in $C(Z)$ of $\operatorname{span}\{K(\cdot, y)|_Z : y \in Z\}$. $K$ is universal if $\mathcal{K}(Z) = C(Z)$ for every compact $Z \subseteq X$.

**Theorem (Micchelli-Xu-Zhang).** (i) $K$ is universal if and only if, for every compact $Z$ and every finite regular signed Borel measure $\nu$ on $Z$, $\int_Z\int_ZK(x,y)\,d\nu(x)\,d\nu(y) = 0$ implies $\nu = 0$. (ii) If $X = \mathbb{R}^d$ and $K(x, y) = \int_{\mathbb{R}^d}e^{i\langle x - y, t\rangle}\,d\rho(t)$ for a finite nonnegative Borel measure $\rho$, then $K$ is universal if and only if $\operatorname{supp}\rho$ is a uniqueness set for Fourier transforms of compactly supported finite signed Borel measures: whenever such a $\nu$ has $\hat\nu = 0$ on $\operatorname{supp}\rho$, then $\nu = 0$. In particular universality holds whenever $\operatorname{supp}\rho$ has positive Lebesgue measure, so the Gaussian kernel $e^{-\|x-y\|^2/\sigma^2}$ and the Laplacian kernel $e^{-\|x-y\|/\sigma}$, $\sigma > 0$, are universal.

## Expansion

By the Riesz representation theorem, $\mathcal{K}(Z) \ne C(Z)$ iff a nonzero signed measure annihilates all $K(\cdot, y)$, and integrating against the kernel converts annihilation into the vanishing of $\iint K\, d\nu\, d\nu$. For translation-invariant kernels, Bochner's theorem rewrites this double integral as $\int |\hat\nu(t)|^2 d\rho(t)$, so universality reduces to whether the Fourier transform of a compactly supported measure, an entire function of exponential type, can vanish on $\operatorname{supp}\rho$ without being zero. A good expansion adds pages for the annihilating-measure criterion and the Fourier uniqueness-set condition.

## Depends on

- [Canonical feature map of a reproducing kernel Hilbert space](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/reproducing-kernel/feature-map.md)
- [Universal kernels are characteristic](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/characteristic-kernels/is-characteristic-of-universal.md)

## Proof depends on

- [Characterization of characteristic translation-invariant kernels](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/characteristic-kernels/is-characteristic-iff-support-eq-univ.md)
- [Universal kernels are characteristic](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/characteristic-kernels/is-characteristic-of-universal.md)

## Sources

- Charles A. Micchelli, Yuesheng Xu, Haizhang Zhang, *Universal kernels*, Journal of Machine Learning Research 7 (2006), Theorems 3 and 17 and Section 4 (characterizations of universality, translation-invariant case). [https://www.jmlr.org/papers/v7/micchelli06a.html](https://www.jmlr.org/papers/v7/micchelli06a.html)
