# Definition of a site-frequency count from branch mutations

Let $n\ge 2$ be an integer and let $G$ be a Kingman genealogy of $n$ sampled leaves, stopped at their most recent common ancestor. For each $k=2,\ldots,n$, enumerate the $k$ branch segments in the epoch with $k$ ancestral lineages in any order. Use the same enumeration for $D_{k,\ell}$, the number of sampled leaves descended from segment $(k,\ell)$, and $M_{k,\ell}$, the number of mutations on that segment, where $1\le\ell\le k$. Mutations follow the infinite-sites model at rate $\theta/2$ per unit branch length for a finite real $\theta\ge 0$: each mutation marks a distinct site, and its derived type is carried by exactly the sampled descendants of its segment. For $1\le i<n$, define the unfolded site-frequency count by

$$
\xi_i:=\sum_{k=2}^{n}\sum_{\ell=1}^{k}\mathbf{1}_{\{D_{k,\ell}=i\}}M_{k,\ell},
$$

where the indicator is one if $D_{k,\ell}=i$ and zero otherwise. The sum does not depend on the enumeration.

## Depends on

- [Branches of a Kingman genealogy, epoch by epoch](../poisson-mutation-on-the-kingman-genealogy/kingman-branch.md)
- [Infinite-sites mutation on the Kingman genealogy](../poisson-mutation-on-the-kingman-genealogy/kingman-mutation-kernel.md)

## Proof depends on

None.

## Sources

- M. Birkner, J. Blath and B. Eldon, Statistical properties of the site-frequency spectrum associated with Λ-coalescents, Genetics 195 (2013), 1037–1053; arXiv:1305.6043v2, equation (2) (Kingman specialization) and Appendix A.6, equation (27), p. 50.
