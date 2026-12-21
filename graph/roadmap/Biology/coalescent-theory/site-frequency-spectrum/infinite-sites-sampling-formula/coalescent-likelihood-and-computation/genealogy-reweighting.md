# Reweighting genealogies from one chain for a likelihood curve

Let $D$ be the observed sequences in the single-population model with constant size and no recombination. Write $g(G \mid \Theta)$ for the Kingman density of a genealogy $G$ in expected mutations per site, with $\Theta = 4N_e\mu$ for effective size $N_e$ and neutral mutation rate $\mu$ per site per generation.

Fix the sampling value $\Theta_0 > 0$. Let $G_1,\ldots,G_m$, with $m \ge 1$, be genealogies sampled from one Markov chain whose equilibrium law is the genealogy posterior given $D$ at $\Theta_0$. For a candidate $\Theta > 0$, the importance-sampling statistic used by Felsenstein and coauthors to trace the likelihood curve is

$$
\frac{1}{m}\sum_{i=1}^m \frac{g(G_i \mid \Theta)}{g(G_i \mid \Theta_0)}.
$$

## Depends on

- [The Kingman genealogy prior in mutations per site](mutation-scaled-genealogy-prior.md)
- [Posterior density of a genealogy at a fixed population parameter](fixed-parameter-genealogy-posterior.md)
- [The genealogy-integrated likelihood and its kernels](coalescent-likelihood-kernel.md)
- [Importance-sampling estimate](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/is-estimate.md)

## Sources

- J. Felsenstein, M. K. Kuhner, J. Yamato and P. Beerli, *Likelihoods on coalescents: a Monte Carlo sampling approach to inferring parameters from population samples of molecular data*, IMS Lecture Notes–Monograph Series 33 (1999), 163–185, [authors' manuscript](https://felsenst.github.io/papers/ims/ims.tex), §4 (lines 334–381) and §5 (lines 394–410, final sample average in the displayed formula).
