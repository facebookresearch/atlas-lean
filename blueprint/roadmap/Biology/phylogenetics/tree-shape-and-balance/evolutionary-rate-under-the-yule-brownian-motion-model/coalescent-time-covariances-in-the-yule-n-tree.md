# Coalescent-time covariances in the Yule n-tree

This page concerns the standard Yule tree conditioned on $n$ tips, and the times back to the common ancestors of pairs of randomly chosen tips. It answers how the variance of one such time, and its covariances with the times of an overlapping pair and of a disjoint pair, behave for large $n$.

**Setting.** The standard Yule $n$-tree is the Yule (pure-birth) tree with birth rate $\lambda=1$, conditioned to have $n$ tips at the observation time. For four tips $i,j,k,l$ sampled without replacement from the standard ($\lambda=1$) Yule $n$-tree, let $\tau^{(n)}_1,\tau^{(n)}_2,\tau^{(n)}_3$ be the times back to the most recent common ancestors of the pairs $(i,j)$, $(i,k)$ and $(l,k)$ (two pairs sharing a tip, and two disjoint pairs). Variances and covariances are taken over the random tree and the random sample of tips.

**Proposition.** As $n\to\infty$, $\mathrm{Var}\,\tau^{(n)}_1=\pi^2/6+O(n^{-1}\log^2n)$, $\mathrm{Cov}(\tau^{(n)}_1,\tau^{(n)}_2)=2-\pi^2/6+O(n^{-1}\log^2n)$ and $\mathrm{Cov}(\tau^{(n)}_1,\tau^{(n)}_3)=3-5\pi^2/18+O(n^{-1}\log^2n)$.

## Expansion

The variance of the sample variance of a Brownian trait on the Yule tree involves second moments of coalescence times of pairs, triples and quadruples of tips, which converge to the constants above.

## Sources

- Krzysztof Bartoszek and Serik Sagitov, "A consistent estimator of the evolutionary rate", Journal of Theoretical Biology 371 (2015), 69–78, <https://doi.org/10.1016/j.jtbi.2015.01.019>; numbering as in arXiv:1408.5007: Proposition 3.1.
