# Joint law and generating function of the site-frequency spectrum

Under the Kingman coalescent with $n$ lineages and infinite-sites mutation, mutations arise as independent Poisson processes of rate $\theta/2$ on the branches of the genealogy (Tavaré 2004, Sec. 3). Hence, conditionally on the genealogy, the components $\xi_1, \dots, \xi_{n-1}$ of the site-frequency spectrum are independent Poisson variables with means $\frac\theta2 L_i$, where $L_i$ is the [total length of branches subtending $i$ sample copies](../expected-site-frequency-spectrum/sfs-length.md), and their joint probability generating function is $E\bigl[\prod_i z_i^{\xi_i}\bigr] = E\bigl[\exp\bigl(\frac\theta2\sum_i (z_i - 1)L_i\bigr)\bigr]$ for $z_i \in [0, 1]$. In particular $\mathrm{Cov}(\xi_i, \xi_j) = \frac{\theta^2}{4}\mathrm{Cov}(L_i, L_j)$ for $i \ne j$ (the [covariance of two SFS entries](covariance-count.md)), so for $n \ge 3$ and $\theta>0$ the components are dependent although they are conditionally independent; for $n = 2$ there is the single component $\xi_1$. The first and second moments are Fu's formulas (as stated in Birkner, Blath and Eldon 2013, Theorem S0.5). A recursion or closed expression for the joint law itself is not stated on this page; it is a separate target, listed in the Expansion.

## Depends on


- [Conditional moments of site-frequency counts under Poisson mutation](conditional-moments-of-site-frequency-counts.md)
- [Total branch length subtending $i$ sample copies](../expected-site-frequency-spectrum/sfs-length.md)
- [Covariance of two SFS entries](covariance-count.md)
- [Marked Kingman model with random-joining topology](../pairwise-differences-under-poisson-mutation/kingman-tree-mutation-measure.md)

## Expansion

1. Use the marked genealogy, the conditional law of its mutation counts, and the epoch decomposition to state the conditional product-Poisson law for the frequency classes, with means $\theta L_i/2$.
2. Establish the joint probability generating function as a functional of $(L_1,\ldots,L_{n-1})$.
3. Give a recursion over coalescent events for the joint law of the spectrum or the joint moment generating function of the branch-length vector. The recursion for the size of a single sampled lineage supplies probabilities for the mean, not for the joint law.
4. Complete the moment checks: evaluate the first-moment sum to obtain $\mathbb{E}[\xi_i]=\theta/i$, and give Fu’s Kingman variance and covariance formulas.
5. For each $n\ge3$, exhibit distinct indices $i,j$ with $\mathrm{Cov}(L_i,L_j)\ne0$ to witness dependence of the counts when $\theta>0$. For $n=2$ there is no distinct pair.

## Proof depends on

- [Conditional law of the counts given the genealogy in the marked model](../pairwise-differences-under-poisson-mutation/has-cond-distrib-kingman-tree-mutation-m.md)
- [Site-frequency count as a sum over branch mutations](sfs-count-as-branch-sum.md)
- [Mean of a Kingman SFS entry as a sum over epochs](kingman-sfs-mean-by-epoch.md)
- [Recursion for the size of a sampled Kingman lineage](kingman-lineage-size-recursion.md)

## Sources

- S. Tavaré, Ancestral inference in population genetics, in *Lectures on Probability Theory and Statistics*, Lecture Notes in Math. 1837, Springer, 2004, 1–188.
- Original result: Y.-X. Fu, Statistical properties of segregating sites, Theor. Popul. Biol. 48 (1995), 172–197. <https://doi.org/10.1006/tpbi.1995.1025> The moment formulas follow Birkner, Blath and Eldon (2013), Theorem S0.5.
- M. Birkner, J. Blath and B. Eldon, Statistical properties of the site-frequency spectrum associated with Λ-coalescents, Genetics 195 (2013), 1037–1053. <https://doi.org/10.1534/genetics.113.156612>
