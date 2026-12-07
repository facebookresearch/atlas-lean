# Yule-Harding model: lognormal root configurations

This page asks how the number of root ancestral configurations is distributed for large $n$. The gene tree and the species tree share one labeled topology with $n$ leaves, and that topology is drawn under the Yule-Harding model.

**Setting.** For a gene tree and a species tree, an *ancestral configuration* at an internal node of the species tree is a distinct set of gene lineages that can be present at that node. The *root configurations* are those at the root, and $c_r$ is their number. Their number measures the cost of computing gene tree probabilities under the multispecies coalescent. Assume the gene tree and species tree have the same labeled topology with $n$ leaves. This topology is drawn under the *Yule-Harding model*, which is the distribution on labeled topologies with $n$ leaves induced by choosing a labeled history with $n$ leaves uniformly at random. Write $\mathbb{E}_n$ and $\mathbb{V}_n$ for the mean and the variance under this model. Write $\log$ for the natural logarithm and $\mathcal{N}(0,1)$ for the standard normal distribution. The arrow $\to$ is convergence in distribution as $n \to \infty$, and $a_n \sim b_n$ means $a_n/b_n \to 1$.

**Recursive structure.** Let $R_n$ be the number of root configurations. Then $R_1 = 0$, and for $n \ge 2$

$$R_n \stackrel{d}{=} (R_{I_n} + 1)(R^*_{n-I_n} + 1),$$

where $\stackrel{d}{=}$ is equality in distribution, $R^*$ is an independent copy and $I_n$ is the size of the left root subtree. Under the Yule-Harding distribution (equivalently ordered histories), $I_n$ is uniform on $\{1,\dots,n-1\}$.

**Theorem.** (Yule-Harding model) The same lognormal limit holds with $(\mu,\sigma^2) \approx (0.351, 0.008)$: $\big(\log c_r - \mathbb{E}_n[\log c_r]\big)/\sqrt{\mathbb{V}_n[\log c_r]} \to \mathcal{N}(0,1)$ with $\mathbb{E}_n[\log c_r] \sim \mu n$ and $\mathbb{V}_n[\log c_r] \sim \sigma^2 n$.

## Expansion

The root of the species tree sees, from each root subtree, either the single lineage that has coalesced at that subtree's root or one of its own root configurations, hence the product of $(R+1)$ factors. Taking logarithms turns the multiplicative recursion into an additive one, $\log(R_n) \approx \log(R_{I_n}+1) + \log(R^*_{n-I_n}+1)$, to which central limit theorems for additive functionals of random split trees apply, giving linear mean and variance. Yule-Harding trees are more balanced, giving faster typical growth $e^{0.351n}$ and smaller fluctuations.

## Sources

- Filippo Disanto, Michael Fuchs, Ariel R. Paningbatan and Noah A. Rosenberg, "The distributions under two species-tree models of the number of root ancestral configurations for matching gene trees and species trees", arXiv:2006.09106 (2020), Proposition lognormyul, <https://doi.org/10.48550/arXiv.2006.09106>.
