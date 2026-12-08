# Structured coalescent for a recessive sweep

This page describes the genealogy, at a neutral locus linked to a completely recessive beneficial allele, of a sample taken when the allele fixes, traced back through the sweep while recombination moves lineages between genetic backgrounds.

In a diploid Wright–Fisher population of size $N$, a beneficial allele $B$ (wild type $b$) has genotype fitnesses $BB : Bb : bb = 1+s : 1+sh : 1$ with dominance $h \in [0,1]$. As $N \to \infty$, $s \to 0$ with $2Ns \to \alpha$, its frequency converges to the diffusion $dX = \alpha\big(h + X(1-2h)\big)X(1-X)\,dt + \sqrt{X(1-X)}\,dW$, where $W$ is a standard Brownian motion. For $h = 0$ this is $dX = \alpha X^2(1-X)\,dt + \sqrt{X(1-X)}\,dW$. Let $X^*$ be this diffusion started at $0$ and conditioned to hit $1$, and $T^*$ its fixation time (the length of the sweep). Write $\mathbb P_0$ and $\mathbb E_0$ for probability and expectation with $X^*$ started at $0$, and $\approx$ for asymptotic equivalence as $\alpha \to \infty$ (the ratio of the two sides tends to $1$).

Take a sample of $n$ lineages at the fixation time $T^*$, each carrying a neutral locus linked to the selected locus at recombination rate $\rho$ (if $r$ is the probability per generation of a recombination between the two loci, $2Nr \to \rho$). Given the path of $X^*$, the structured coalescent follows these lineages back in time $\beta = T^* - t$, $0 \le \beta \le T^*$. It records the numbers $K^b_\beta$ and $K^w_\beta$ of lines in the beneficial and in the wild-type background and starts at $(K^b_0, K^w_0) = (n, 0)$. With $x = X^*_{T^*-\beta}$, each pair of beneficial lines merges at rate $1/x$, each pair of wild-type lines merges at rate $1/(1-x)$, each beneficial line moves to the wild-type background at rate $\rho(1-x)$, and each wild-type line moves to the beneficial background at rate $\rho x$.

A single lineage stays in the beneficial background when, started from $(1,0)$, the process is still at $(1,0)$ at $\beta = T^*$, the start of the sweep. A sample ends the sweep with $K^b_{T^*} + K^w_{T^*}$ distinct lineages. For $n \ge 2$ and $1 \le k \le n$, $c_{\lambda,n,k}$ denotes a constant that depends on $\lambda$, $n$ and $k$ but not on $\alpha$.

**Theorem (genealogy, $h = 0$).** In the structured coalescent along the sweep, with recombination rate $\rho$ between the selected and a neutral locus scaled as $\rho/\sqrt\alpha \to \lambda \in (0,\infty)$, a single lineage stays in the beneficial background with probability $\approx \mathbb E_0[e^{-\lambda\sqrt\alpha\,T^*}]$, and, for $n \ge 2$ and $1 \le k \le n$, a sample of $n$ lineages in the beneficial background ends the sweep with $k$ distinct lineages with probability tending to a constant $c_{\lambda,n,k} \in (0,1)$, that is, $\mathbb P_0[K^b_{T^*} + K^w_{T^*} = k \mid (K^b_0, K^w_0) = (n,0)] \to c_{\lambda,n,k}$.

## Depends on

None.

## Proof depends on

- [Rescaled recessive sweep path limit](rescaled-recessive-sweep-path-limit.md)

## Expansion

The structured coalescent result follows because the lineages spend time of order $1/\sqrt\alpha$ at frequencies of order $1/\sqrt\alpha$, during which both coalescence (rate inversely proportional to frequency) and recombination at rate $\rho = \lambda\sqrt\alpha$ act on comparable scales.

As context, and not as part of the theorem: the source reads this result heuristically (its remarks after Theorem 2 say this reading is not a formal convergence result) as saying that linked diversity is reduced over a recombination distance of order $\sqrt\alpha$, narrower than the $\alpha/\log\alpha$ of a co-dominant sweep ($h = 1/2$) with the same $\alpha$, and that the reduction does not take the star-like form of a classical sweep, in which each lineage leaves the beneficial background independently and the lineages that do not leave it coalesce at the start of the sweep.

## Sources

- Greg Ewing, Joachim Hermisson, Peter Pfaffelhuber, Johannes Rudolf, "Selective sweeps for recessive alleles and for other modes of dominance", *Journal of Mathematical Biology* 63 (2011), 399–431, <https://doi.org/10.1007/s00285-010-0382-4>; preprint arXiv:1005.5536, <https://doi.org/10.48550/arXiv.1005.5536>. Numbering of the arXiv version: Theorem 2 (Section 3).
