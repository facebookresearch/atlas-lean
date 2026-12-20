# Conditional moments of site-frequency counts under Poisson mutation

Let $G$ be the Kingman genealogy of $n$ sampled genes, with [holding times](../../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md) $T_k$, and let infinite-sites mutations fall on its branches as a Poisson process of rate $\theta/2$ per unit of branch length. Let $\xi_i$ be the number of sites at which exactly $i$ genes carry the mutant type, and $L_i$ the [total length of the branches subtending exactly $i$ leaves](../expected-site-frequency-spectrum/sfs-length.md). Then, given $G$, the $\xi_i$ are independent Poisson variables with means $\frac\theta2L_i$. Hence $\xi_i$ is square integrable, $E[\xi_i \mid G] = \frac\theta2L_i$ and $E[\xi_i\xi_j \mid G] = \frac{\theta^2}4L_iL_j + \delta_{ij}\frac\theta2L_i$, that is, $\mathrm{Cov}(\xi_i, \xi_j \mid G) = \delta_{ij}\frac\theta2L_i$: the counts have the [conditional moments of the site frequency spectrum given the genealogy](sfscond-moments.md), with branch lengths $L_i$. This conditional Poisson structure is the result of this page; it is this page's own derivation from the Poisson mutation model, since the cited source states only its unconditional consequence below.

As consequences, with $E[L_i] = 2/i$ and $\mathrm{Cov}(L_i, L_j) = 4\sigma_{ij}$ for [Fu's covariance matrix](../fu-s-covariances-of-the-site-frequency-spectrum/fu-sigma.md) $\sigma_{ij}$, the laws of total expectation and covariance give Fu's formulas (Birkner, Blath and Eldon 2013, Theorem S0.5, after Fu 1995): the [expected site frequency spectrum](../expected-site-frequency-spectrum/integral-sfs.md) $E[\xi_i] = \theta/i$ and [Fu's covariance of the site frequency spectrum](../fu-s-branch-length-covariances-for-every-sample/covariance-count-kingman-eq-fu-sigma.md) $\mathrm{Cov}(\xi_i, \xi_j) = \delta_{ij}\theta/i + \theta^2\sigma_{ij}$, which are stated and proved on those pages.

## Depends on


- [Conditional moments of the site frequency spectrum given the genealogy](sfscond-moments.md)
- [Total branch length subtending $i$ sample copies](../expected-site-frequency-spectrum/sfs-length.md)
- [Fu's covariance matrix $\sigma_{ij}$](../fu-s-covariances-of-the-site-frequency-spectrum/fu-sigma.md)
- [Holding times of Kingman's coalescent](../../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md)
- [Branches of a Kingman genealogy, epoch by epoch](../poisson-mutation-on-the-kingman-genealogy/kingman-branch.md)
- [Infinite-sites mutation on the Kingman genealogy](../poisson-mutation-on-the-kingman-genealogy/kingman-mutation-kernel.md)
- [Definition of a site-frequency count from branch mutations](sfs-count-as-branch-sum.md)

## Proof depends on


- [Expected block counts weighted by coalescence times sum to $2/i$](../expected-site-frequency-spectrum/sum-block-count-mul-inv-choose-two.md)
- [Fu's branch-length covariances under Kingman's coalescent](../fu-s-branch-length-covariances-for-every-sample/covariance-sfs-length-eq-four-mul-fu-sig.md)
- [Total of independent Poisson branch counts is conditionally Poisson](../poisson-mutation-on-the-kingman-genealogy/has-cond-distrib-sum-of-branch-mutation.md)
- [Square integrability of the branch-length classes](mem-lp-sfs-length.md)

## Expansion

1. Given the genealogy, use the Kingman mutation kernel and the branch-count definition to write each frequency count as a sum over its class of branch segments. The Poisson-sum lemma gives the conditional marginal law for each class. Prove joint conditional independence of the class sums using disjointness of the classes and conditional independence of the branch counts.
2. Derive the conditional means, mixed second moments, and covariances from the conditional Poisson laws. Use square integrability of the branch-length classes to verify square integrability of the counts. Compare the resulting identities with [conditional SFS moments under Kingman's coalescent](sfs-cond-moments-kingman.md).
3. For the unconditional consequences, apply total expectation to obtain $E[\xi_i]=(\theta/2)E[L_i]$ and total covariance to obtain $\operatorname{Cov}(\xi_i,\xi_j)=E[\operatorname{Cov}(\xi_i,\xi_j\mid G)]+\operatorname{Cov}(\frac{\theta}{2}L_i,\frac{\theta}{2}L_j)$ for $1\le i,j<n$. The existing [mean identity](integral-count.md) and [covariance identity](covariance-count.md) take the conditional moments as hypotheses; they are downstream consumers, not prerequisites for proving the conditional moments.
4. Use the existing holding-time-weighted expected block-count identity to obtain $E[L_i]=2/i$, and the existing Kingman branch-length covariance $\operatorname{Cov}(L_i,L_j)=4\sigma_{ij}$. Once the conditional-moment hypothesis is established, these are the inputs to the existing expected SFS and Fu covariance formulas.

## Sources

- M. Birkner, J. Blath and B. Eldon, Statistical properties of the site-frequency spectrum associated with Λ-coalescents, Genetics 195 (2013), 1037–1053. <https://arxiv.org/abs/1305.6043>
- Original result: Y.-X. Fu, Statistical properties of segregating sites, Theor. Popul. Biol. 48 (1995), 172–197. <https://doi.org/10.1006/tpbi.1995.1025> The formulas follow Birkner, Blath and Eldon (2013), Theorem S0.5.
