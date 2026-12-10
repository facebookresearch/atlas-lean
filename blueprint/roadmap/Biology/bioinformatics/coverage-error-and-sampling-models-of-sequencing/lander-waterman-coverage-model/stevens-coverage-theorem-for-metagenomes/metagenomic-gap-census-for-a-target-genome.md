# Metagenomic gap census for a target genome

This page is about sequencing a mixed sample of many species. It asks how many gaps stay in the genome of one chosen target species after a given number of reads, when each read comes from the target only with some probability.

A sample yields $N$ reads, each independently derived from a target species with probability $p$ (its relative abundance in the read pool). A target read covers a fraction $a$ of the target's (circularised, composite) genome, that is, the read length divided by the target's genome size. Let $G$ be the number of gaps in the target and $K = \min(N, \lfloor 1/a \rfloor)$, the largest number of reads that fit on the target without overlap. Here $\lfloor x \rfloor$ is the largest integer not above $x$, and $\binom{m}{j}$ is the binomial coefficient. Stevens' theorem is the case of one circle covered by $n$ arcs of length $a$, where $n$ is the number of arcs.

**Theorem.** For $g \ge 1$,

$$P(G = g) = \sum_{k=g}^{K} (-1)^{k-g} \binom{k}{g} \binom{N}{k}\, p^{k}\, (1 - k a)^{k-1} (1 - p k a)^{N-k},$$

For $p = 1$ this reduces to Stevens' theorem with $n = N$.

## Expansion

Conditioning on the number $n \sim \mathrm{Bin}(N, p)$ of target reads, $P(G = g) = \sum_n \binom{N}{n}p^n(1-p)^{N-n}\, P_{\text{Stevens}}(G = g \mid n)$. Using $\binom{n}{g}\binom{n-g}{k-g} = \binom{n}{k}\binom{k}{g}$ and $\binom{N}{n}\binom{n}{k} = \binom{N}{k}\binom{N-k}{n-k}$ and exchanging the sums, the inner sum over $j = n - k$ is $\sum_j \binom{N-k}{j} \big(p(1-ka)\big)^{j}(1-p)^{N-k-j} = (1 - pka)^{N-k}$ by the binomial theorem, which leaves the closed form.

## Sources

- M. C. Wendl, K. Kota, G. M. Weinstock, M. Mitreva, "Coverage theories for metagenomic DNA sequencing based on a generalization of Stevens' theorem", Journal of Mathematical Biology 67 (2013) 1141–1161, Section 2.1 (Theorem 1, Gap Census) and Methods (Proof of Theorem 1), <https://doi.org/10.1007/s00285-012-0586-x> (PMC3795925).
- W. L. Stevens, "Solution to a geometrical problem in probability", Annals of Eugenics 9 (1939) 315–320, main result (the solution of the circle-covering problem), <https://doi.org/10.1111/j.1469-1809.1939.tb02216.x>.
