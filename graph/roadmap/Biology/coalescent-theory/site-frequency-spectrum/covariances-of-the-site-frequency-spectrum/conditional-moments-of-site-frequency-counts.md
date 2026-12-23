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
- [Product Poisson law of frequency classes on a fixed Kingman tree](poisson-law-of-frequency-classes-on-a-fixed-tree.md)
- [Square integrability of a conditionally Poisson count](../poisson-mutation-on-the-kingman-genealogy/mem-lp-two-nat-cast-of-has-cond-distrib.md)
- [Conditional mean of a conditionally Poisson count](../poisson-mutation-on-the-kingman-genealogy/cond-exp-nat-cast-of-has-cond-distrib-po.md)
- [Conditional variance of a conditionally Poisson count](../poisson-mutation-on-the-kingman-genealogy/cond-var-nat-cast-of-has-cond-distrib-po.md)
- [Random-joining law on block-size lists](../expected-site-frequency-spectrum/random-joining.md)
- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)
- [Conditional SFS moments under Kingman's coalescent](sfs-cond-moments-kingman.md)
- [Unconditional mean from the conditional moments](integral-count.md)
- [Unconditional covariance from the conditional moments](covariance-count.md)
- [Expected number of blocks of size $i$](../expected-site-frequency-spectrum/join-step-iterate-count.md)
- [Expected coalescent holding time](../../kingman-s-coalescent-and-watterson-s-estimator/integral-t.md)
- [Expected site frequency spectrum](../expected-site-frequency-spectrum/integral-sfs.md)
- [Fu's covariance of the site frequency spectrum](../fu-s-branch-length-covariances-for-every-sample/covariance-count-kingman-eq-fu-sigma.md)

## Expansion

1. For a random genealogy $G$, verify that grouping the branch counts by descendant number is measurable and gives the fixed-tree product law conditionally on $G$.
2. Prove square integrability of the counts and the conditional mean, mixed second moment and covariance identities. Verify the moment hypotheses of [conditional SFS moments under Kingman's coalescent](sfs-cond-moments-kingman.md) for the σ-algebra generated by the random-joining block-size history and holding times, taking the counts to be zero outside $1\le i<n$.

## Sources

- M. Birkner, J. Blath and B. Eldon, Statistical properties of the site-frequency spectrum associated with Λ-coalescents, Genetics 195 (2013), 1037–1053. <https://arxiv.org/abs/1305.6043>
- Original result: Y.-X. Fu, Statistical properties of segregating sites, Theor. Popul. Biol. 48 (1995), 172–197. <https://doi.org/10.1006/tpbi.1995.1025> The formulas follow Birkner, Blath and Eldon (2013), Theorem S0.5.
- R. Durrett, [*Probability Models for DNA Sequence Evolution*](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf#page=62), 2nd ed., Springer (2008), §2.1, Theorem 2.1 and its proof, pp. 53–54 (expected spectrum and $E[L_i]=2/i$), and Theorem 2.2, p. 55 (unconditional variances and covariances).
