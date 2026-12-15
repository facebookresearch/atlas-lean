# Ordered Jaccard index equals the k-mer Jaccard index for paralogs

**Definitions.** For a string $s$ let $K(s)$ be its set of $k$-mers. With $E(s,s')$ the edit distance and $\ell$ the length of an optimal alignment ($\max(|s|,|s'|) \le \ell \le |s| + |s'|$), the edit error is $\mathrm{err}(s,s') = E(s,s')/\ell$. A **segmental duplication** (SD) within error threshold $\varepsilon$ is a pair of paralogous sequences $(G_i, G_j)$ of a genome with $\mathrm{err}(G_i, G_j) \le \varepsilon$, alignment length $\ell \ge 1000$, and overlap of at most $\varepsilon \cdot n$ bases between the copies. A **colinear $k$-mer matching** between $s$ and $s'$ is a set of index pairs $(i,j)$ such that the $k$-mers starting at $i$ in $s$ and at $j$ in $s'$ are equal and no two pairs cross ($i < i'$ iff $j < j'$); $s \circledast s'$ is the size of a maximum colinear matching, and the **ordered Jaccard index** is

$$\hat J(s, s') = \frac{s \circledast s'}{|K(s) \cup K(s')|}.$$

**Lemma.** Let $s$ and $s'$ be two paralog sequences that have been mutated under the assumptions of the SD error model following the originating copy event, and assume that their shared $k$-mers were also shared before any mutation occurred and that $s$ contains no repeated $k$-mers (an assumption made by the SD error model). The page assumes the edits preserve order (substitutions and indels) and that each shared $k$-mer is, in both $s$ and $s'$, an unmutated copy of the same occurrence in the ancestral sequence. Then the ordered Jaccard index $\hat J(s,s')$ of $s$ and $s'$ is equal to the Jaccard index

$$\hat J(s,s') = J\big(K(s), K(s')\big) = \frac{|K(s) \cap K(s')|}{|K(s) \cup K(s')|}.$$

If the conditions of the lemma are satisfied, $s \circledast s'$ can be calculated in linear time by a simple scan through $s$ and $s'$ at the same time.

## Remarks

**The source's version.** Išerić, Alkan, Hach and Numanagić state as Lemma 1 (Methods, "Putative SD detection") that if paralog sequences $s$ and $s'$ have been mutated, after the copy event that created them, under the SD error model's assumptions, and their shared $k$-mers were already shared prior to all mutations, then their ordered Jaccard index $\hat J(s,s')$ equals the Jaccard index $J(K(s),K(s'))$. Their proof observes that in the maximal matching all $k$-mers are colinear, since $s$ has no repeated $k$-mers, an assumption of the SD error model, and they add that when Lemma 1's conditions hold one can compute $s \circledast s'$ in linear time by scanning $s$ and $s'$ together. They also write that, as Lemma 1 directly implies, the lower bound $\tau$ of Eq. 1 holds for $\hat J$ too. They note that the key assumption of Lemma 1, that two paralogs share only the $k$-mers left unmutated after the copy event, sometimes fails on real data in practice (Methods, "Putative SD detection"). Their SD error model includes the following argument: finding duplicated regions under so large an error threshold is hard, since almost every technique that approximates edit distance, with proven guarantees or without them, fails at dissimilarity this high [11, 17], if the errors are genuinely random; but they are not, as earlier work [22] showed the SD mutation process to be a mix of two mutation processes that are independent of each other, background point mutations, that is PSVs (paralogous sequence variants), and large-scale block edits, so that the total error rate $\varepsilon$ is the sum of two error rates that are independent, $\varepsilon_P$, the PSV mutation rate, and $\varepsilon_B$, the block edit rate, of which only $\varepsilon_P$ arises from mutations that are truly random (Methods, "SD error model"). The source states Lemma 1 under its SD error model, which includes large-scale block edits; the statement above assumes order-preserving edits, and assumes the shared $k$-mers are unmutated copies of the same ancestral occurrences.

## Depends on

- [Edit distance algorithm](../../../../../../ComputerScience/string-algorithms/edit-distance/edit-distance.md)
- [The k-mers of a string](../../../../sequencing-and-genome-assembly/de-bruijn-graph-genome-assembly/kmers.md)

## Expansion

Since $s$ has no repeated $k$-mers, each shared $k$-mer occurs once in $s$ and can be matched at most once, so $s \circledast s' \le |K(s) \cap K(s')|$. Conversely, every shared $k$-mer is an unmutated copy of one ancestral $k$-mer, so its positions in $s$ and $s'$ descend from the same ancestral position; point mutations and indels preserve the order of surviving ancestral positions, so all shared $k$-mers are matched colinearly. So under these hypotheses the two indices coincide.

## Sources

- H. Išerić, C. Alkan, F. Hach, I. Numanagić, "Fast characterization of segmental duplication structure in multiple genome assemblies", Algorithms for Molecular Biology 17:4 (2022), Methods: Definition 1, "SD error model", and "Putative SD detection" with Lemma 1 and its proof, <https://doi.org/10.1186/s13015-022-00210-2>, PMCID PMC8932185.
