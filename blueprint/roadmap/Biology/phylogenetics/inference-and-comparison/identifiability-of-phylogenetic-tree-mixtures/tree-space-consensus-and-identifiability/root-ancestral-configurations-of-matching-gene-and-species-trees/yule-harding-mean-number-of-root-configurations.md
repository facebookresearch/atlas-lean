# Yule-Harding mean number of root configurations

This page asks how fast the mean number of root ancestral configurations grows with $n$. The gene tree and the species tree share one labeled topology with $n$ leaves, and that topology is drawn under the Yule-Harding model.

**Setting.** For a gene tree and a species tree, an *ancestral configuration* at an internal node of the species tree is a distinct set of gene lineages that can be present at that node. The *root configurations* are those at the root, and $c_r$ is their number. Their number measures the cost of computing gene tree probabilities under the multispecies coalescent. Assume the gene tree and species tree have the same labeled topology with $n$ leaves. This topology is drawn under the *Yule-Harding model*, which is the distribution on labeled topologies with $n$ leaves induced by choosing a labeled history with $n$ leaves uniformly at random. Write $\mathbb{E}_n$ for the mean under this model. The relation $a_n \sim b_n$ means $a_n/b_n \to 1$ as $n \to \infty$.

**Recursive structure.** Let $R_n$ be the number of root configurations. Then $R_1 = 0$, and for $n \ge 2$

$$R_n \stackrel{d}{=} (R_{I_n} + 1)(R^*_{n-I_n} + 1),$$

where $\stackrel{d}{=}$ is equality in distribution, $R^*$ is an independent copy and $I_n$ is the size of the left root subtree. Under the Yule-Harding distribution (equivalently ordered histories), $I_n$ is uniform on $\{1,\dots,n-1\}$.

**Theorem.** (Yule-Harding moments) $\mathbb{E}_n[c_r] \sim k_e^n$ with $k_e = 1/(1 - e^{-2\pi\sqrt{3}/9}) \approx 1.42538682$.

## Expansion

The root of the species tree sees, from each root subtree, either the single lineage that has coalesced at that subtree's root or one of its own root configurations, hence the product of $(R+1)$ factors. The mean growth $k_e$ comes from singularity analysis of the generating function.

## Sources

- Filippo Disanto, Michael Fuchs, Ariel R. Paningbatan and Noah A. Rosenberg, "The distributions under two species-tree models of the number of root ancestral configurations for matching gene trees and species trees", arXiv:2006.09106 (2020), Proposition propken (with Proposition propyu, Table 1), <https://doi.org/10.48550/arXiv.2006.09106>.
