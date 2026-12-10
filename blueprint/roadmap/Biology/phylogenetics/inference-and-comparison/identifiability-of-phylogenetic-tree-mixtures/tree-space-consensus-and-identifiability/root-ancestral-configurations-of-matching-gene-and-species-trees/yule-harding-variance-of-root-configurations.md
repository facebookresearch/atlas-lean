# Yule-Harding variance of root configurations

This page asks how fast the variance of the number of root ancestral configurations grows with $n$. The gene tree and the species tree share one labeled topology with $n$ leaves, and that topology is drawn under the Yule-Harding model. The page also asks the same question for the total number of configurations.

**Setting.** For a gene tree and a species tree, an *ancestral configuration* at an internal node of the species tree is a distinct set of gene lineages that can be present at that node. The *root configurations* are those at the root, and $c_r$ is their number. The *total number of configurations* is the sum, over all nodes of the species tree, of the number of ancestral configurations at that node. Assume the gene tree and species tree have the same labeled topology with $n$ leaves. This topology is drawn under the *Yule-Harding model*, which is the distribution on labeled topologies with $n$ leaves induced by choosing a labeled history with $n$ leaves uniformly at random. Write $\mathbb{V}_n$ for the variance under this model. The relation $a_n \sim b_n$ means $a_n/b_n \to 1$ as $n \to \infty$.

**Theorem.** (Yule-Harding moments) $\mathbb{V}_n[c_r] \sim k_v^n$ with $k_v \approx 2.0449954971$; the total number of configurations over all nodes has the same exponential growth rates.

## Sources

- Filippo Disanto, Michael Fuchs, Ariel R. Paningbatan and Noah A. Rosenberg, "The distributions under two species-tree models of the number of root ancestral configurations for matching gene trees and species trees", arXiv:2006.09106 (2020), Proposition propyuv (with Table 1), <https://doi.org/10.48550/arXiv.2006.09106>.
