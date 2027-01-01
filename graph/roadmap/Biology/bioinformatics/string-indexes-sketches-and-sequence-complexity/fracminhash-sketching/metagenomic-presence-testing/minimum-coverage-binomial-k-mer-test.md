# Minimum-coverage binomial k-mer test

This page concerns how the binomial $k$-mer presence test is adjusted when the sample does not cover the whole genome. Low sequencing depth can leave a present organism with few sketched $k$-mers in the sample. A minimum coverage parameter sets how much of the genome must be seen.

**Setting.** Fix a $k$-mer length $k$, an ANI threshold $A \in (0, 1)$ and a level $\alpha \in (0, 1)$. Let $G$ be a FracMinHash sketch of a reference genome's $k$-mers: for a scale factor $0 < s \le 1$ and a fixed uniform hash function $h$ from $k$-mers to $[0, 4^k]$, $G$ is the set of the reference's $k$-mers $x$ with $h(x) \le s\,4^k$. Let $K = |G|$ be the number of sketched $k$-mers. Under the simple mutation model, a genome with average nucleotide identity (ANI) $a \in [0, 1]$ to the reference is obtained by mutating each site of the reference independently with probability $1 - a$. Each $k$-mer of $G$ then survives unmutated independently with probability $a^k$, and the sketch of the mutated genome is the random set

$$G^{a} = \{ g \in G : \chi_g = 1 \}, \qquad \chi_g \overset{\text{iid}}{\sim} \mathrm{Bernoulli}(a^k).$$

For a single reference ($N = 1$), the sample sketch is $S = G^{a}$, where $a$ is the unknown ANI of the sample organism to the reference, and $a = 0$ if the organism is absent from the sample. Write $\mathrm{Binom}(n, p)$ for the binomial distribution with $n$ trials and success probability $p$. For $n$ $k$-mers, $q(n, k, A, \alpha)$ is the largest integer $q$ with $\Pr(X \ge q) \ge \alpha$ for $X \sim \mathrm{Binom}(n, A^k)$. The binomial $k$-mer test declares the organism present iff $|S| \ge q(K, k, A, \alpha)$.

**Definition.** Let $C \in (0, 1]$ be a minimum coverage: the fraction of the genome's sketched $k$-mers that must be present in the sample for the organism to count as present. Requiring minimum coverage $C$ replaces $K$ by $\lfloor C K \rfloor$ in the test, so the organism is declared present iff $|S| \ge q(\lfloor C K \rfloor, k, A, \alpha)$, where $\lfloor \cdot \rfloor$ is the integer floor.

## Depends on

- [The k-mers of a string](../../../sequencing-and-genome-assembly/de-bruijn-graph-genome-assembly/kmers.md)
- [Binomial k-mer test controls false negatives](binomial-k-mer-test-controls-false-negatives.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The test disentangles low-abundance sample organisms, which have few $k$-mers in the sample because of low coverage and are handled by the minimum coverage $C$, from organisms that are diverged from the reference, which have few $k$-mers because of mutation (Section 1.3; Section 2.4).

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, "YACHT: an ANI-based statistical test to detect
  microbial presence/absence in a metagenomic sample", Bioinformatics 40 (2024) btae047, Sections 2.1–2.2
  (the simple mutation model and its assumptions; Definitions 1 and 2), Section 2.3 (Definition 3 and Algorithm 1), Section 2.4 (Algorithm 2), Section 1.3 (contribution), <https://doi.org/10.1093/bioinformatics/btae047> (PMC10868342).
