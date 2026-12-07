# Uniform model: lognormal root configurations

This page asks how the number of root ancestral configurations is distributed for large $n$. The gene tree and the species tree share one labeled topology with $n$ leaves, and that topology is chosen uniformly at random among all labeled topologies of that size.

**Setting.** For a gene tree and a species tree, an *ancestral configuration* at an internal node of the species tree is a distinct set of gene lineages that can be present at that node. The *root configurations* are those at the root, and $c_r$ is their number. Their number measures the cost of computing gene tree probabilities under the multispecies coalescent. Assume the gene tree and species tree have the same labeled topology with $n$ leaves. This topology is drawn under the *uniform model*, that is, uniformly at random from the set of labeled topologies with $n$ leaves. Write $\mathbb{E}_n$ and $\mathbb{V}_n$ for the mean and the variance under this model. Write $\log$ for the natural logarithm and $\mathcal{N}(0,1)$ for the standard normal distribution. The arrow $\to$ is convergence in distribution as $n \to \infty$, and $a_n \sim b_n$ means $a_n/b_n \to 1$.

**Recursive structure.** Let $R_n$ be the number of root configurations. Then $R_1 = 0$, and for $n \ge 2$

$$R_n \stackrel{d}{=} (R_{I_n} + 1)(R^*_{n-I_n} + 1),$$

where $\stackrel{d}{=}$ is equality in distribution, $R^*$ is an independent copy and $I_n$ is the size of the left root subtree. Under the uniform distribution on labeled topologies (equivalently ordered unlabeled topologies), $\mathbb{P}[I_n = j] = C_{j-1}C_{n-j-1}/C_{n-1}$, with Catalan numbers $C_k = \binom{2k}{k}/(k+1)$.

**Theorem.** (Uniform model) $\big(\log c_r - \mathbb{E}_n[\log c_r]\big)/\sqrt{\mathbb{V}_n[\log c_r]} \to \mathcal{N}(0,1)$ with $\mathbb{E}_n[\log c_r] \sim \mu n$, $\mathbb{V}_n[\log c_r] \sim \sigma^2 n$, $(\mu,\sigma^2) \approx (0.272, 0.034)$.

## Expansion

The root of the species tree sees, from each root subtree, either the single lineage that has coalesced at that subtree's root or one of its own root configurations, hence the product of $(R+1)$ factors. Taking logarithms turns the multiplicative recursion into an additive one, $\log(R_n) \approx \log(R_{I_n}+1) + \log(R^*_{n-I_n}+1)$, to which central limit theorems for additive functionals of random split trees apply, giving linear mean and variance. Under the uniform model $e^{0.272n} \approx 1.313^n$ is close to but below the mean growth $(4/3)^n$, as expected from Jensen's inequality for a lognormal.

## Sources

- Filippo Disanto, Michael Fuchs, Ariel R. Paningbatan and Noah A. Rosenberg, "The distributions under two species-tree models of the number of root ancestral configurations for matching gene trees and species trees", arXiv:2006.09106 (2020), Proposition lognormunil (Table 1), <https://doi.org/10.48550/arXiv.2006.09106>.
