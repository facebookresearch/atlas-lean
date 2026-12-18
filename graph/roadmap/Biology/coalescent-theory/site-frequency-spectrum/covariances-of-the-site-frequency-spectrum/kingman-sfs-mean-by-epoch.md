# Mean of a Kingman SFS entry as a sum over epochs

In the marked Kingman genealogy of a sample of integer size $n\ge2$, let $\theta/2$ be the mutation rate per unit branch length, with $\theta\ge0$. Assume known ancestral states and distinct sites for distinct mutations. For an integer $1\le i<n$, let $\xi_i$ count sites at which the derived state occurs in exactly $i$ sampled leaves. Write $p_n(k,i)$ for the probability that a uniformly chosen lineage among the $k$ lineages present in the $k$-lineage interval subtends $i$ leaves, and let $g(n,k)$ be the expected duration of that interval, equal to $1/\binom{k}{2}$ for $2\le k\le n$. Then

$$
\mathbb{E}[\xi_i]=\frac{\theta}{2}\sum_{k=2}^{n-i+1}p_n(k,i)\,k\,g(n,k).
$$

## Depends on

- [Marked Kingman model with random-joining topology](../pairwise-differences-under-poisson-mutation/kingman-tree-mutation-measure.md)

## Proof depends on

- [Mean SFS entry is θ/2 times the mean branch length of its class](integral-count.md)

## Sources

- M. Birkner, J. Blath and B. Eldon, “Statistical properties of the site-frequency spectrum associated with Λ-coalescents,” Genetics 195 (2013), 1037–1053, doi:10.1534/genetics.113.156612; arXiv:1305.6043v2, Proposition 1.1, p. 13, and Appendix A.2, equation (14), pp. 46–47; Kingman rates from equations (1), (2), and (6)–(8).
