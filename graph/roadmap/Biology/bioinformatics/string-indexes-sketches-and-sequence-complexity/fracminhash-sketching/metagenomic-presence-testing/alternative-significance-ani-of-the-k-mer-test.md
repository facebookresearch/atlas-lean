# Alternative significance ANI of the k-mer test

This page concerns a distribution-free proxy for the power of the exclusive $k$-mer presence test. It asks at which true ANI below the threshold a reference organism is still reported present as often as a present organism is missed.

**Setting.** Fix a $k$-mer length $k$, an ANI threshold $A \in (0, 1)$ and a level $\alpha$. Let $G_1, \dots, G_N$ be FracMinHash sketches of $N \ge 1$ reference genomes, and let $\tilde G_i = G_i \setminus \bigcup_{j \neq i} G_j$ be the exclusive $k$-mers of genome $i$. Under the simple mutation model, each $k$-mer of $G_i$ survives independently with probability $a_i^k$, where $a_i$ is the ANI of organism $i$ in the sample to reference $i$. The sample is $S = \bigcup_{i=1}^{N} G_i^{a_i}$, and $S_i = \tilde G_i \cap S$. For $n$ $k$-mers, $q(n, k, A, \alpha)$ is the largest integer $q$ with $\Pr(X \ge q) \ge \alpha$ for $X \sim \mathrm{Binom}(n, A^k)$. Organism $i$ is declared present iff $|S_i| \ge q(|\tilde G_i|, k, A, \alpha)$. The probability $\Pr(\,\cdot \mid a_i = a)$ is taken under the model when organism $i$ has ANI $a$. A false positive is declaring organism $i$ present although $a_i < A$.

**Proposition.** Let $1/2 < \alpha < 1$ and $q(|\tilde G_i|, k, A, \alpha) \ge 1$. The alternative significance ANI $a_i^{\alpha}$ is the unique solution in $(0, 1)$ of $\Pr\bigl(|S_i| \ge q(|\tilde G_i|, k, A, \alpha) \bigm| a_i = a_i^{\alpha}\bigr) = 1 - \alpha$; it satisfies $a_i^{\alpha} \le A$, and an organism with true ANI below $a_i^{\alpha}$ is reported as a false positive with probability less than $1 - \alpha$.

## Depends on

- [The k-mers of a string](../../../sequencing-and-genome-assembly/de-bruijn-graph-genome-assembly/kmers.md)
- [Binomial k-mer test controls false negatives](binomial-k-mer-test-controls-false-negatives.md)
- [Exclusive k-mer test for several references](exclusive-k-mer-test-for-several-references.md)

## Proof depends on

- [Binomial k-mer test controls false negatives](binomial-k-mer-test-controls-false-negatives.md)

## Remarks

The source's claims beyond the statement above. The closer $a_i^{\alpha}$ is to $A$, the narrower the range of ANIs in which the test is likely to make a false positive (Section 2.6).

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, "YACHT: an ANI-based statistical test to detect
  microbial presence/absence in a metagenomic sample", Bioinformatics 40 (2024) btae047, Sections 2.1–2.2
  (the simple mutation model and its assumptions; Definitions 1 and 2), Section 2.3 (Definition 3), Section 2.5 (Definition 4), Section 2.6 (Definition 5, Eq. (1) and $a_i^{\alpha} \le A$), Section 3, Theorem 2 (the condition $1/2 < \alpha < 1$), <https://doi.org/10.1093/bioinformatics/btae047> (PMC10868342).
