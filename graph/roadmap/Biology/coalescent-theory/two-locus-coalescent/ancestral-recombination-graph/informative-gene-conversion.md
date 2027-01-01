# Start and length of an informative gene conversion

Fix a lineage with a nonempty set $A$ of ancestral marker positions on sites $1,\ldots,L+1$, with $L\ge 1$. Write $a=\min A$ and $b=\max A$. Use the [rightward gene-conversion model](gene-conversion-tract.md) with uniform initiation and geometric length $Z$ of mean $m\ge 1$.

A conversion is **informative** on this lineage if it separates the ancestral markers into two nonempty groups. For a start after site $j$, let

$$
E_j=\{\varnothing\ne A\cap(j,j+Z]\subsetneq A\},\qquad p_j=\Pr(E_j).
$$

For a start to the left of $a$, the tract must reach $a$ but stop short of $b$. For $a\le j < b$, it need only reach the first ancestral marker strictly to the right of $j$.

Padhukasahasram and Rannala use the finite set of gaps $J=\{j\in\mathbb Z:a-50m\le j\le b\}$. This cutoff approximates the contribution of starts to the left; it does not bound the tract length.

Suppose the initiation rate is positive, the branch is eligible for their conversion proposal ($b-a>1$) and $\sum_{j\in J}p_j>0$. Given an informative conversion on this branch, the prior assigns gap $g\in J$ probability

$$
\frac{p_g}{\sum_{j\in J}p_j}.
$$

At a chosen gap $g$ with $p_g>0$, the length has the conditional law $\Pr(Z=z\mid E_g)$ for positive integers $z$.

## Depends on

- [Gene conversion on ancestral material](gene-conversion-tract.md)

## Sources

- B. Padhukasahasram and B. Rannala, *Bayesian Population Genomic Inference of Crossing Over and Gene Conversion*, Genetics 189 (2011), 607–619, Materials and Methods, opening paragraph and “Adding (or removing) a pair of gene-conversion and coalescence nodes”, including the definitions of $p(g)$ and $d(z)$ and their agreement with the uniform-rate prior. <https://pmc.ncbi.nlm.nih.gov/articles/PMC3189816/>
