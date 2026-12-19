# Diploid identity-by-descent recursion for distinct individuals

**Lemma (Barton, Etheridge and Véber, §2.2, equation (2)).** Fix a locus and a diploid pedigree with discrete, non-overlapping generations $s=0,1,2,\ldots$, with the reference population at $s=0$. For each $t\ge 1$, the parents of generation-$t$ individuals are in generation $t-1$. Each offspring inherits one uniformly chosen copy from each parent, with independent choices across meioses, including when both parental roles are filled by the same individual. Let $P_{ik}(t)$ be the probability that a uniformly sampled copy from individual $i$ in generation $t$ came from individual $k$ in generation $t-1$. For individuals $k,l$ in any generation $s\ge 0$, let $F_{kl}(s)$ denote their identity-by-descent coefficient, with $F_{kk}(s)$ comparing the two distinct copies within $k$. Define the coefficient for independent uniform draws, allowing the same copy to be drawn twice when $k=l$, by

$$F^*_{kl}(s)=\begin{cases}F_{kl}(s),&k\ne l,\\[2pt]\tfrac12(1+F_{kk}(s)),&k=l.\end{cases}$$

The diagonal adjustment accounts for the probability $1/2$ of drawing the same copy twice. For $t\ge 1$ and distinct generation-$t$ individuals $i,j$, condition on the parents of their independently sampled copies. The transmissions to $i$ and $j$ are independent even if both sampled copies came from the same parent. Thus

$$F_{ij}(t)=\sum_{k,l}P_{ik}(t)P_{jl}(t)F^*_{kl}(t-1),$$

where $k,l$ range over generation $t-1$.

## Depends on

- [Diploid identity-by-descent coefficients](diploid-identity-by-descent-coefficients.md)

## Sources

- N. H. Barton, A. M. Etheridge and A. Véber, “The infinitesimal model: definition, derivation, and implications,” Theoretical Population Biology 118 (2017), 50–73, <https://doi.org/10.1016/j.tpb.2017.06.001>; §2.2, “Identity by descent and the segregation variance,” p. 7, and “Recursions for identity by descent,” p. 8, equation (2) and the definition immediately following it in the [February 2016 preprint](https://doi.org/10.1101/039768).
