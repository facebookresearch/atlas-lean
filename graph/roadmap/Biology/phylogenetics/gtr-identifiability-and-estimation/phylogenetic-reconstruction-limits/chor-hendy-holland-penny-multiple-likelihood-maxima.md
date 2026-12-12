# Chor-Hendy-Holland-Penny multiple maxima of phylogenetic likelihood

The likelihood of branch lengths on a fixed phylogenetic tree need not be unimodal: already for four taxa under the two-state symmetric model there are data sets with several isolated maxima or with a continuum of maximizing branch lengths.

Let $T$ be a fixed unrooted binary tree on four taxa with edge flip probabilities $p_e\in[0,\tfrac12]$ under the Cavender–Farris–Neyman model, and for observed site-pattern frequencies $\widehat f$ let $\ell(p)=\sum_s\widehat f_s\log P_{T,p}(s)$ be the log-likelihood.

**Theorem (Chor–Hendy–Holland–Penny, 2000).** Under the hypotheses above there exist pattern-frequency vectors $\widehat f$ for which $\ell$ has at least two isolated global maximizers, and vectors for which the set of maximizers is a continuum:

$$
\exists\,\widehat f:\ \#\operatorname*{arg\,max}_{p}\ \ell(p)\ge2,\qquad \exists\,\widehat f:\ \operatorname*{arg\,max}_{p}\ \ell(p)\ \text{is uncountable}.
$$

The analysis uses Hadamard coordinates, in which the site-pattern probabilities on a quartet become products of edge parameters, so the likelihood surface can be studied analytically.

## Depends on

None.

## Proof depends on

- [Hadamard conjugation for group-based models](../../phylogenetic-invariants/hadamard-conjugation-for-group-based-models.md)
- [Symmetric two-state model on a branch](../../distance-methods/pulley-principle-logdet-distances-and-felsenstei/two-state.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-state CFN likelihood on a fixed tree in Hadamard coordinates.
2. Analytic study of the likelihood surface for small trees.
3. Explicit data sets with multiple or non-isolated maxima.

## Sources

- [B. Chor, M. D. Hendy, B. R. Holland and D. Penny, *Multiple Maxima of Likelihood in Phylogenetic Trees: An Analytic Approach*, Molecular Biology and Evolution (2000)](https://doi.org/10.1093/oxfordjournals.molbev.a026252)
