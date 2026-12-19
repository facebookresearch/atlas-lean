# Steel-Szekely-Hendy non-identifiability of trees under unknown rate variation

When sites evolve at rates drawn from an unknown distribution, different phylogenetic trees can produce identical site-pattern distributions; if the rate distribution is known, the tree is identifiable by inverting its moment generating function.

Let site rates be i.i.d. draws of a nonnegative random variable $R$ with $\mathbb E R=1$, and consider the two-state symmetric model on unrooted binary trees with edge lengths $t_e>0$, scaled so that an edge of length $t$ flips with probability $(1-e^{-2t})/2$; conditional on $R=r$ a site evolves with lengths $rt_e$. Let $M_R(s)=\mathbb E\,e^{sR}$.

**Theorem (Steel–Székely–Hendy, 1994).** Under the hypotheses above, there exist two distinct quartet topologies, edge lengths and rate laws $R,R'$ inducing the same distribution of site patterns; conversely, if the law of $R$ is known, the topology and edge lengths are determined by the site-pattern distribution through the corrected distances

$$
d(x,y)=-\tfrac12\,M_R^{-1}\big(1-2\,\mathbb P(\sigma_x\ne\sigma_y)\big),
$$

Here $M_R^{-1}$ denotes the inverse of the strictly increasing function $M_R$ on $(-\infty,0]$; the factor $\tfrac12$ comes from the scaling $\mathbb P(\sigma_x\ne\sigma_y)=\tfrac12\big(1-M_R(-2d(x,y))\big)$. The corrected distances form a tree metric, which determines the tree and its edge lengths; the non-identifiability construction uses Hadamard conjugation.

## Depends on

- [Symmetric two-state model on a branch](../../distance-methods/pulley-principle-logdet-distances-and-felsenstei/two-state.md)

## Proof depends on

- [Hadamard conjugation for group-based models](../../phylogenetic-invariants/hadamard-conjugation-for-group-based-models.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Rates-across-sites mixtures and the site-pattern spectrum via Hadamard conjugation.
2. Construction of rate distributions making distinct trees indistinguishable.
3. Identifiability when the rate distribution is known.

## Sources

- [M. A. Steel, L. A. Szekely and M. D. Hendy, *Reconstructing Trees When Sequence Sites Evolve at Variable Rates*, Journal of Computational Biology (1994)](https://doi.org/10.1089/cmb.1994.1.153)
