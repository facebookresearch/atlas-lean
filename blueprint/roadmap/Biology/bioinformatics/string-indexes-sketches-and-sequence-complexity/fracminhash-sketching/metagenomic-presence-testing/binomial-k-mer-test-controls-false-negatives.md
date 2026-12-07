# Binomial k-mer test controls false negatives

This page concerns a hypothesis test for whether a metagenomic sample contains an organism whose genome lies within a given average nucleotide identity (ANI) of one reference genome. The test uses only the number of sketched $k$-mers that the sample shares with the reference.

**Simple mutation model.** Fix a $k$-mer length $k$. A genome with average nucleotide identity (ANI) $a \in [0, 1]$ to a reference is obtained by mutating each site of the reference independently with probability $1 - a$. Let $G$ be a FracMinHash sketch of the reference's $k$-mers. For a scale factor $0 < s \le 1$ and a fixed uniform hash function $h$ from $k$-mers to $[0, 4^k]$, $G$ is the set of the reference's $k$-mers $x$ with $h(x) \le s\,4^k$. Assume (with $k$ large and the scale factor small) that each sketched $k$-mer occurs once in the genome, that sketched $k$-mers do not overlap, and that mutation never creates a sketched $k$-mer. Then each $k$-mer of $G$ survives unmutated independently with probability $a^k$, and the sketch of the mutated genome is the random set

$$G^{a} = \{ g \in G : \chi_g = 1 \}, \qquad \chi_g \overset{\text{iid}}{\sim} \mathrm{Bernoulli}(a^k).$$

For a single reference ($N = 1$), the sample sketch is $S = G^{a}$, where $a$ is the unknown ANI of the sample organism to the reference, and $a = 0$ if the organism is absent from the sample. Write $\mathrm{Binom}(n, p)$ for the binomial distribution with $n$ trials and success probability $p$. Fix an ANI threshold $A \in (0, 1)$ and a level $\alpha \in (0, 1)$. A false negative is declaring the organism absent although $a \ge A$.

**Hypothesis boundary.** For $n$ $k$-mers, ANI threshold $A$ and level $\alpha$, let $q(n, k, A, \alpha)$ be the largest integer $q$ with

$$\Pr(X \ge q) \ge \alpha, \qquad X \sim \mathrm{Binom}(n, A^k).$$

**Theorem.** For a single reference ($N = 1$) with $K = |G|$ sketched $k$-mers, $|S| \sim \mathrm{Binom}(K, a^k)$, and declaring the organism present iff $|S| \ge q(K, k, A, \alpha)$ has false-negative probability at most $1 - \alpha$ whenever $a \ge A$.

## Depends on

- [The k-mers of a string](../../../sequencing-and-genome-assembly/de-bruijn-graph-genome-assembly/kmers.md)

## Proof depends on

None.

## Expansion

Because all sketched $k$-mers have the same survival probability, the number of shared $k$-mers is a sufficient statistic, and testing $a \ge A$ is testing $a^k \ge A^k$ for a binomial success probability. The boundary $q$ is the $\alpha$-quantile cut of $\mathrm{Binom}(n, A^k)$. Because the binomial tail is increasing in the success probability, any organism with $a \ge A$ shares at least $q$ $k$-mers with probability at least $\alpha$. The test thus controls false negatives.

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, "YACHT: an ANI-based statistical test to detect
  microbial presence/absence in a metagenomic sample", Bioinformatics 40 (2024) btae047, Section 2.3,
  Definition 3 and Algorithm 1, <https://doi.org/10.1093/bioinformatics/btae047> (PMC10868342).
