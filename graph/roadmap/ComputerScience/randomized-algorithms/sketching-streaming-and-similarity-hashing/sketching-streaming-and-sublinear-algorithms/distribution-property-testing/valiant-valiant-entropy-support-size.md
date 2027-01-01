# Valiant–Valiant: estimating the unseen with $n/\log n$ samples

Valiant and Valiant showed that order $n/\log n$ samples are necessary and sufficient to estimate the entropy of a distribution on $n$ elements, and its support size when all nonzero probabilities are at least $1/n$, to small constant accuracy, by linear-programming reconstruction of the unseen part of the histogram.

**Theorem (Valiant and Valiant, 2011).** There is an absolute constant $\varepsilon_0 \in (0, 1/2)$ such that for every $\varepsilon \in (0, \varepsilon_0]$ there are constants $c_1(\varepsilon) \gt c_2(\varepsilon) \gt 0$ and $n_0(\varepsilon) \ge 2$ such that for all $n \ge n_0(\varepsilon)$ the following hold (all samples independent; $H(p) = -\sum_i p_i \log p_i$). (a) Entropy, for distributions supported on at most $n$ elements: there is an estimator that, given $\lceil c_1 n / \log n \rceil$ samples from such a $p$, outputs $\hat H$ with $|\hat H - H(p)| \le \varepsilon$ with probability at least $2/3$; and no estimator using at most $c_2 n / \log n$ samples achieves this for every such $p$. (b) Support size, for distributions all of whose nonzero probabilities are at least $1/n$ (so the support has at most $n$ elements): there is an estimator that, given $\lceil c_1 n / \log n \rceil$ samples, outputs $\hat S$ with $|\hat S - |\mathrm{supp}(p)|| \le \varepsilon n$ with probability at least $2/3$; and no estimator using at most $c_2 n / \log n$ samples achieves this for every such $p$. Each lower bound is proved on the same promise class as the corresponding upper bound. The restriction to small $\varepsilon$ is necessary for the lower bounds: for instance for $\varepsilon \ge 1/2$ the constant output $n/2$ estimates the support size within $\varepsilon n$ without samples.

## Expansion

The estimator computes the fingerprint of the sample, the numbers $F_j$ of domain elements that appear exactly $j$ times, and solves a linear program for a histogram (a multiset of probabilities) whose expected fingerprint under Poissonized sampling is close to the observed one on the small counts; frequently seen elements are estimated empirically, and the target property is evaluated on the reconstructed histogram. The lower bounds construct, for each property, two distributions in the promise class whose values differ by more than $2\varepsilon$ (respectively $2\varepsilon n$) but whose fingerprint distributions with $c_2 n / \log n$ samples are close in total variation; closeness is proved by new central limit theorems for generalized multinomial distributions in Wasserstein distance.

Key unstated prerequisites needed before this node is ready for formalization:

- Shannon entropy, support size, and sample fingerprints, which are sufficient statistics for symmetric properties.
- Poissonization and linear programming over histograms, with the error analysis of the reconstructed histogram.
- Central limit theorems for generalized multinomial distributions, used to show that the fingerprint distributions of the lower-bound pair are close.

## Depends on

- [Shannon entropy](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [Shannon entropy](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Sources

- G. Valiant and P. Valiant, “Estimating the unseen: an $n/\log(n)$-sample estimator for entropy and support size, shown optimal via new CLTs”, *Proceedings of the 43rd Annual ACM Symposium on Theory of Computing (STOC 2011)* (2011), 685–694, [doi:10.1145/1993636.1993727](https://doi.org/10.1145/1993636.1993727) (main results: the $O(n/\log n)$-sample estimators for entropy and support size and the matching lower bounds for small constant accuracy).
