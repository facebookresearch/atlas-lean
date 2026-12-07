# Complete coverage of a metagenomic target

This page is about recovering the whole genome of one chosen target species from a mixed sample of many species. It asks how likely it is that the target gets reads and that those reads leave no gap in its genome.

A sample yields $N$ reads, each independently derived from a target species with probability $p$ (its relative abundance in the read pool). A target read covers a fraction $a$ of the target's (circularised, composite) genome, that is, the read length divided by the target's genome size. Let $G$ be the number of gaps in the target and $K = \min(N, \lfloor 1/a \rfloor)$, the largest number of reads that fit on the target without overlap. Here $\lfloor x \rfloor$ is the largest integer not above $x$, and $\binom{m}{j}$ is the binomial coefficient. For $g \ge 1$, $P(G = g)$ is the probability that the target has exactly $g$ gaps, given by the metagenomic gap census as

$$P(G = g) = \sum_{k=g}^{K} (-1)^{k-g} \binom{k}{g} \binom{N}{k}\, p^{k}\, (1 - k a)^{k-1} (1 - p k a)^{N-k}.$$

**Theorem.** In this setting, the probability that the target receives at least one read and is completely covered is $1 - (1-p)^N - \sum_{g \ge 1} P(G = g)$ (the event that no read comes from the target, of probability $(1-p)^N$, contributes to no term with $g \ge 1$).

## Expansion

Because complete coverage requires all gaps to close, it is reached much later than high fractional coverage. Departures of observed coverage from the formula reflect sequence-dependent bias, which can be approximated by lowering the effective read length.

## Sources

- M. C. Wendl, K. Kota, G. M. Weinstock, M. Mitreva, "Coverage theories for metagenomic DNA sequencing based on a generalization of Stevens' theorem", Journal of Mathematical Biology 67 (2013) 1141–1161, Section 2.2 (Corollary 1, Complete Coverage), <https://doi.org/10.1007/s00285-012-0586-x> (PMC3795925).
