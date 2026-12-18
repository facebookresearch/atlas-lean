# Epoch decomposition of an unfolded SFS entry

Take the marked Kingman genealogy on an integer number $n\ge2$ of sampled leaves with mutation rate $\theta/2$ per unit branch length, where $\theta\ge0$. Assume that ancestral states are known and that distinct mutations affect distinct sites. For each $k=2,\ldots,n$, index the lineages present during the interval with $k$ ancestral lineages by $\ell=1,\ldots,k$ in any order. Let $d_{k,\ell}$ be the number of sampled leaves descended from lineage $\ell$, and let $M_{k,\ell}$ count the mutations on that lineage during the interval. For every integer $1\le i<n$, the number $\xi_i$ of sites with derived state in exactly $i$ sampled leaves satisfies

$$
\xi_i=\sum_{k=2}^{n}\sum_{\ell=1}^{k}\mathbf{1}_{\{d_{k,\ell}=i\}}M_{k,\ell},
$$

where $\mathbf{1}_A$ is $1$ when $A$ holds and $0$ otherwise.

## Depends on

- [Marked Kingman model with random-joining topology](../pairwise-differences-under-poisson-mutation/kingman-tree-mutation-measure.md)

## Proof depends on

None.

## Sources

- M. Birkner, J. Blath and B. Eldon, “Statistical properties of the site-frequency spectrum associated with Λ-coalescents,” Genetics 195 (2013), 1037–1053, doi:10.1534/genetics.113.156612; arXiv:1305.6043v2, Appendix A.6, equation (27), p. 50.
