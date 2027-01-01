# Posterior density of a genealogy at a fixed population parameter

Let $D$ be the observed nonrecombining DNA sequences in the constant-size, randomly mating population model. Fix a value $\Theta_0 > 0$ of $\Theta = 4N_e\mu$, with effective population size $N_e$ and neutral mutation rate $\mu$ per site per generation. Write $g(G \mid \Theta_0)$ for the Kingman prior density of the genealogy $G$ with times in expected mutations per site. Let $P(D \mid G)$ be the probability of the sequences on that tree under the fixed nucleotide substitution model, with sites evolving independently.

For data with positive genealogy-integrated likelihood $P(D \mid \Theta_0)$, the target of the genealogy sampler is the posterior density

$$
\pi_{\Theta_0}(G \mid D) =
\frac{P(D \mid G)\,g(G \mid \Theta_0)}{P(D \mid \Theta_0)},
\qquad
P(D \mid \Theta_0) = \int g(G \mid \Theta_0)\,P(D \mid G)\,dG.
$$

The integral uses the same sum over histories and integration over times as the prior density.

## Depends on

- [The Kingman genealogy prior in mutations per site](mutation-scaled-genealogy-prior.md)
- [Site likelihood of a phylogenetic tree](../../../../phylogenetics/likelihood-and-parsimony/felsenstein-s-pruning-algorithm/likelihood.md)
- [The genealogy-integrated likelihood and its kernels](coalescent-likelihood-kernel.md)

## Sources

- M. K. Kuhner, J. Yamato and J. Felsenstein, *Applications of Metropolis-Hastings genealogy sampling*, IMA Volumes in Mathematics and its Applications 87 (1997), 183–192, [authors' manuscript](https://felsenst.github.io/papers/ima/ima.tex), Introduction (lines 78–91, 122–127) and Methods (lines 140–166, first display).
- J. Felsenstein, M. K. Kuhner, J. Yamato and P. Beerli, *Likelihoods on coalescents: a Monte Carlo sampling approach to inferring parameters from population samples of molecular data*, IMS Lecture Notes–Monograph Series 33 (1999), 163–185, [authors' manuscript](https://felsenst.github.io/papers/ims/ims.tex), §3 (lines 275–285, 309–316) and §4 (lines 338–383, integral for the sequence probability).
