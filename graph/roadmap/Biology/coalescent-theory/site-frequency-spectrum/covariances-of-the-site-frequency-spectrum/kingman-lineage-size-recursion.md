# Recursion for the size of a sampled Kingman lineage

For each integer $n\ge2$, use the genealogy of the marked Kingman model and ignore the mutation marks. The genealogy starts from $n$ singleton blocks, merges each unordered pair of current blocks at rate one, and stops at one block. For integers $2\le k\le n$ and $b$, let $p_n(k,b)$ be the probability that a block chosen uniformly among the $k$ blocks present during the interval with $k$ lineages contains exactly $b$ sampled leaves. Set $p_n(k,b)=0$ for $b<1$ or $b>n-k+1$. At $k=n$, $p_n(n,1)=1$. For $2\le k<n$ and $1\le b\le n-k+1$,

$$
p_n(k,b)=\frac{b-1}{n-1}p_{n-1}(k,b-1)+\frac{n-1-b}{n-1}p_{n-1}(k,b).
$$

## Depends on

- [Marked Kingman model with random-joining topology](../pairwise-differences-under-poisson-mutation/kingman-tree-mutation-measure.md)

## Proof depends on

None.

## Sources

- M. Birkner, J. Blath and B. Eldon, “Statistical properties of the site-frequency spectrum associated with Λ-coalescents,” Genetics 195 (2013), 1037–1053, doi:10.1534/genetics.113.156612; arXiv:1305.6043v2, Appendix A.1, Proposition A1, Kingman specialization, p. 46.
