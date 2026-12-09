# Identifiability of overcomplete sparse dictionaries up to signed permutation

An overcomplete unit-column dictionary $D \in \mathbb{R}^{d \times m}$ is uniquely determined up to column permutation and sign flips from $s$-sparse samples $X = DZ$ whenever $2s < \operatorname{spark}(D)$ and the samples are sufficiently rich across supports.

Let $d \ge 1$, $m > d$, and $s \ge 1$, and let $D \in \mathbb{R}^{d \times m}$ be a unit-column dictionary satisfying $2s < \operatorname{spark}(D)$ (for instance, $(2s - 1)\mu(D) < 1$). Let $X = D Z \in \mathbb{R}^{d \times N}$ be a sample matrix whose columns $x_\ell = D z_\ell$ satisfy $\|z_\ell\|_0 = s$ for all $\ell \in \{1, \dots, N\}$.

Assume the hypotheses of Aharon, Elad, and Bruckstein (2006, Section 4, Theorem 3): for every $s$-subset $S \subseteq \{1, \dots, m\}$ at least $s + 1$ columns of $Z$ are supported on $S$; every $s + 1$ columns of $X$ whose codes have the same support have rank $s$; and every $s + 1$ columns of $X$ whose codes do not all have the same support have rank $s + 1$.

Then if $\tilde{D} \in \mathbb{R}^{d \times m}$ is any other unit-column dictionary admitting an $s$-sparse factorization $X = \tilde{D} \tilde{Z}$ (with $\|\tilde{z}_\ell\|_0 = s$ for every $\ell$), there exist a permutation matrix $\Pi$ and a diagonal sign matrix $\Sigma \in \operatorname{diag}(\{\pm 1\}^m)$ such that

$$
\tilde{D} = D \Pi \Sigma, \qquad \tilde{Z} = \Sigma \Pi^\top Z.
$$

Hillar and Sommer (2015, Theorem 1) establish finite-sample identifiability from $N = s\binom{m}{s}^2$ sparse codes (polynomial in $m$ for fixed $s$) up to permutation and invertible diagonal scaling under explicit deterministic support-covering conditions.

## Depends on

- [Dictionary spark, sparse-representation uniqueness, and coherence lower bound](spark-and-coherence-lower-bound.md)
- [Overcomplete sparse dictionary and sparse autoencoder model](sparse-autoencoder-and-dictionary-model.md)

## Proof depends on

- [Dictionary spark, sparse-representation uniqueness, and coherence lower bound](spark-and-coherence-lower-bound.md)
- [Overcomplete sparse dictionary and sparse autoencoder model](sparse-autoencoder-and-dictionary-model.md)

## Sources

- M. Aharon, M. Elad, and A. M. Bruckstein, *On the uniqueness of overcomplete dictionaries, and a practical way to retrieve them*, Linear Algebra and its Applications 416(1) (2006), 48–67, Section 4, Theorem 3. <https://doi.org/10.1016/j.laa.2005.06.035>
- C. J. Hillar and F. T. Sommer, *When can dictionary learning uniquely recover sparse data from subsamples?*, IEEE Transactions on Information Theory 61(11) (2015), 6290–6297, Theorem 1. <https://doi.org/10.1109/TIT.2015.2460238>
