# Exclusive k-mer test for several references

This page concerns how the binomial $k$-mer presence test is applied when the reference database holds several genomes. Genomes can share sketched $k$-mers, and the question is which $k$-mers may count as evidence for each organism.

**Setting.** Fix a $k$-mer length $k$. Let $G_1, \dots, G_N$ be FracMinHash sketches of the $k$-mers of $N \ge 1$ reference genomes. For a sketch $G$ and an ANI $a \in [0, 1]$, $G^{a} = \{ g \in G : \chi_g = 1 \}$ with $\chi_g \overset{\text{iid}}{\sim} \mathrm{Bernoulli}(a^k)$ is the sketch of a randomly mutated copy of the genome. A metagenomic sample is modelled as $S = \bigcup_{i=1}^{N} G_i^{a_i}$, with $a_i = 0$ for organisms absent from the sample. The test is the binomial $k$-mer test, which declares an organism present when its sketch shares at least the hypothesis boundary number of $k$-mers with the sample, with $K$ replaced by $\lfloor C K \rfloor$ when a minimum coverage $C$ is required.

**Definition.** For $N \ge 1$ references, the test is applied separately to each genome's **exclusive** $k$-mers $\tilde G_i = G_i \setminus \bigcup_{j \neq i} G_j$ and to $S_i = \tilde G_i \cap S$, so that no shared $k$-mer supports two organisms.

## Depends on

- [The k-mers of a string](../../../sequencing-and-genome-assembly/de-bruijn-graph-genome-assembly/kmers.md)
- [Binomial k-mer test controls false negatives](binomial-k-mer-test-controls-false-negatives.md)
- [Minimum-coverage binomial k-mer test](minimum-coverage-binomial-k-mer-test.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The tests for different references run independently, at the cost of testing each with fewer $k$-mers (Section 2.5); for this reason, references related above the ANI threshold are first thinned to an $A$-distinct subcollection, keeping the larger genome (Section 2.7, Definition 6 and Algorithm 4).

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, "YACHT: an ANI-based statistical test to detect
  microbial presence/absence in a metagenomic sample", Bioinformatics 40 (2024) btae047, Sections 2.1–2.2
  (the simple mutation model and its assumptions; Definitions 1 and 2), Sections 2.3–2.4 (the binomial test, Algorithms 1 and 2), Section 2.5 (Definition 4; its Algorithm 3 computes exclusivity only among the genomes that share a $k$-mer with the sample), Section 2.7 (Definition 6 and Algorithm 4), <https://doi.org/10.1093/bioinformatics/btae047> (PMC10868342).
