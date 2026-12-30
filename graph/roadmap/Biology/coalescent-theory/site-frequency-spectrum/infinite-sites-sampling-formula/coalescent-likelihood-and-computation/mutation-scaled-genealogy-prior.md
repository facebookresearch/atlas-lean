# The Kingman genealogy prior in mutations per site

Consider a random sample of $n \ge 2$ nonrecombining DNA sequences from one randomly mating population of constant effective size $N_e > 0$. Let $\mu > 0$ be the neutral mutation rate per site per generation, and set $\Theta = 4N_e\mu$.

A genealogy $G$ records the ranked labeled history and the lengths $v_k = \mu u_k$ of its coalescence intervals in expected mutations per site. Here $u_k > 0$ is the number of generations spent with $k$ lineages, for $k = n,\ldots,2$. The sampler uses the Kingman prior density

$$
g(G \mid \Theta) = \prod_{k=2}^n \frac{2}{\Theta}
  \exp\!\left(-\frac{k(k-1)}{\Theta} v_k\right).
$$

This is the density for a specified history, including which pair merges at each event. Integration over genealogies sums over the histories and integrates over the $n-1$ time coordinates of each.

## Depends on

- [Kingman's coalescent](../../../coalescents/merger-rate-dirac-zero.md)
- [Ranked labeled history](../../../ranked-labeled-histories-of-coalescent-trees/ranked-history.md)
- [Law of the Kingman genealogy with random-joining topology](../../pairwise-differences-under-poisson-mutation/kingman-genealogy-measure.md)
- [The density of a complete coalescent genealogy](complete-genealogy-density.md)

## Sources

- J. Felsenstein, M. K. Kuhner, J. Yamato and P. Beerli, *Likelihoods on coalescents: a Monte Carlo sampling approach to inferring parameters from population samples of molecular data*, IMS Lecture Notes–Monograph Series 33 (1999), 163–185, [authors' manuscript](https://felsenst.github.io/papers/ims/ims.tex), §2 (lines 192–222, 240–245), §3 (lines 251–267, 309–316) and §4 (lines 334–359, display for the rescaled density).
