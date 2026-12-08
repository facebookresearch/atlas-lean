# Diversity under incomplete dominance sweeps

This page describes the genealogy at a neutral locus linked to a beneficial allele with intermediate dominance during its sweep, and compares the diversity it leaves with the diversity left by a sweep of a co-dominant beneficial allele.

In a diploid Wright–Fisher population of size $N$, a beneficial allele $B$ (wild type $b$) has genotype fitnesses $BB : Bb : bb = 1+s : 1+sh : 1$, with selection coefficient $s$ and dominance $h \in [0,1]$. As $N \to \infty$, $s \to 0$ with $2Ns \to \alpha$, its frequency converges to the diffusion $dX = \alpha\big(h + X(1-2h)\big)X(1-X)\,dt + \sqrt{X(1-X)}\,dW$, where $W$ is a standard Brownian motion. Let $X^*$ be this diffusion started at $0$ and conditioned to hit $1$, and $T^*$ its fixation time (the length of the sweep). A co-dominant sweep is a sweep of an allele with $h = 1/2$; one with selection coefficient $2hs$ has scaled strength $2h\alpha$.

Take a sample of lineages at the fixation time $T^*$, each carrying a neutral locus linked to the selected locus at recombination rate $\rho$ (if $r$ is the probability per generation of a recombination between the two loci, $2Nr \to \rho$). Given the path of $X^*$, the structured coalescent follows these lineages back in time $\beta = T^* - t$, $0 \le \beta \le T^*$, recording the numbers of lines in the beneficial and in the wild-type background, starting with all lines in the beneficial background. With $x = X^*_{T^*-\beta}$, each pair of beneficial lines merges at rate $1/x$, each pair of wild-type lines merges at rate $1/(1-x)$, each beneficial line moves to the wild-type background at rate $\rho(1-x)$, and each wild-type line moves to the beneficial background at rate $\rho x$. A lineage stays in the beneficial background when it is still a single beneficial line at $\beta = T^*$, the start of the sweep. The genealogy is star-like when each lineage leaves the beneficial background independently and the lineages that do not leave it coalesce at the start of the sweep. The diversity patterns of a sweep are the patterns of genetic variation at the linked neutral locus in the sample, as given by this genealogy.

**Theorem.** Let $0 < h < 1$ and let $\rho = \rho_\alpha$ with $\rho\log\alpha/\alpha \to \lambda \in (0,\infty)$. As $\alpha \to \infty$, a single lineage stays in the beneficial background with probability tending to $e^{-\lambda/h}$, and two lineages end the sweep as one lineage with probability tending to $e^{-2\lambda/h}$, which in the limit happens exactly when neither of them leaves the beneficial background; so the genealogy is star-like. The limit depends on $\rho$, $\alpha$ and $h$ only through $\rho\log\alpha/(\alpha h)$, so, up to logarithmic terms in $\alpha$, diversity patterns for $0 < h < 1$ match those of a co-dominant sweep with selection coefficient $2hs$.

## Depends on

None.

## Proof depends on

- [Sweep length for dominance 0 < h < 1](sweep-length-for-dominance-0-h-1.md)

## Sources

- Greg Ewing, Joachim Hermisson, Peter Pfaffelhuber, Johannes Rudolf, "Selective sweeps for recessive alleles and for other modes of dominance", *Journal of Mathematical Biology* 63 (2011), 399–431, <https://doi.org/10.1007/s00285-010-0382-4>; preprint arXiv:1005.5536, <https://doi.org/10.48550/arXiv.1005.5536>. Numbering of the arXiv version: Theorem 4 and Remark 4.4 (Section 4).
