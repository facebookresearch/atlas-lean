# Product Poisson law of frequency classes on a fixed Kingman tree

Fix the Kingman genealogy $g$ of $n\ge 2$ sampled genes at a nonrecombining locus. Stop the tree at their most recent common ancestor and split its branches at each coalescence time. For each resulting segment $b$, let $\ell_b\ge 0$ be its length and $d_b$ the number of sampled genes descended from it. Under the infinite-sites mutation kernel at $g$, the mutation counts $M_b$ are independent Poisson variables with means $(\theta/2)\ell_b$, where $\theta\ge 0$ is real.

For $1\le i<n$, let $B_i=\{b:d_b=i\}$. Write $L_i=\sum_{b\in B_i}\ell_b$ for the length of this class and $\xi_i=\sum_{b\in B_i}M_b$ for its unfolded site-frequency count. Under this kernel the counts $\xi_1,\ldots,\xi_{n-1}$ are mutually independent, with

$$
\xi_i\sim\operatorname{Poisson}\!\left(\frac{\theta}{2}L_i\right)\qquad(1\le i<n).
$$

A zero mean gives the point mass at zero, in particular when $B_i$ is empty or $\theta=0$.

## Depends on

- [Sampled genes below a branch of the genealogy](../pairwise-differences-under-poisson-mutation/branch-block.md)
- [Branch lengths of a Kingman genealogy](../poisson-mutation-on-the-kingman-genealogy/kingman-branch-length.md)
- [Poisson mutation kernel on a Kingman genealogy with topology](../pairwise-differences-under-poisson-mutation/kingman-tree-mutation-kernel.md)
- [Total branch length subtending $i$ sample copies](../expected-site-frequency-spectrum/sfs-length.md)
- [Definition of a site-frequency count from branch mutations](sfs-count-as-branch-sum.md)

## Proof depends on

- [The mutation kernel at a genealogy is a product of Poisson laws](../pairwise-differences-under-poisson-mutation/kingman-tree-mutation-kernel-apply.md)
- [Finite sums of independent Poisson variables are Poisson](../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/poisson-distribution/has-law-sum-poisson-measure.md)
- [Measurable functions of disjoint blocks preserve mutual independence](../../../../Probability/foundations/independence-and-zero-one-laws/i-indep-fun-block-functions.md)
- [The Poisson law with mean zero](../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/poisson-measure-zero.md)

## Sources

- G. Bisschop, [*Graph-based algorithms for Laplace transformed coalescence time distributions*](https://pmc.ncbi.nlm.nih.gov/articles/PMC9514611/), PLoS Computational Biology 18 (2022), e1010532, Methods, subsection on mutation configuration probabilities, paragraphs 1–2 (classification by descendant count, retaining the root), and Results and discussion, paragraph following Table 1 (product of Poisson probabilities for a given tree).
- R. Durrett, [*Probability Models for DNA Sequence Evolution*](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf#page=62), 2nd ed., Springer (2008), §2.1, proof of Theorem 2.1, pp. 53–54 (class lengths), and proof of Theorem 2.2, pp. 56–57 (branch sum and mutation rate).
