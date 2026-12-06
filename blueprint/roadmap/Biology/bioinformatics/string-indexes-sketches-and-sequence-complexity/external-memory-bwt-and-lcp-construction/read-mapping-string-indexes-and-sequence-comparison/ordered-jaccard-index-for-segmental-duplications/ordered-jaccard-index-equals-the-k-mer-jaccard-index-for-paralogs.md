# Ordered Jaccard index equals the k-mer Jaccard index for paralogs

**Definitions.** For a string $s$ let $K(s)$ be its set of $k$-mers. With $E(s,s')$ the edit distance and $\ell$ the length of an optimal alignment ($\max(|s|,|s'|) \le \ell \le |s| + |s'|$), the edit error is $\mathrm{err}(s,s') = E(s,s')/\ell$. A **segmental duplication** (SD) within error threshold $\varepsilon$ is a pair of paralogous sequences $(G_i, G_j)$ of a genome with $\mathrm{err}(G_i, G_j) \le \varepsilon$, alignment length $\ell \ge 1000$, and overlap of at most $\varepsilon \cdot n$ bases between the copies. A **colinear $k$-mer matching** between $s$ and $s'$ is a set of index pairs $(i,j)$ such that the $k$-mers starting at $i$ in $s$ and at $j$ in $s'$ are equal and no two pairs cross ($i < i'$ iff $j < j'$); $s \circledast s'$ is the size of a maximum colinear matching, and the **ordered Jaccard index** is

$$\hat J(s, s') = \frac{s \circledast s'}{|K(s) \cup K(s')|}.$$

**Lemma.** Let $s$ and $s'$ be two paralog sequences that have been mutated under the assumptions of the SD error model following the originating copy event, and assume that their shared $k$-mers were also shared before any mutation occurred and that $s$ contains no repeated $k$-mers (an assumption made by the SD error model). The page assumes the edits preserve order (substitutions and indels) and that each shared $k$-mer is, in both $s$ and $s'$, an unmutated copy of the same occurrence in the ancestral sequence. Then the ordered Jaccard index $\hat J(s,s')$ of $s$ and $s'$ is equal to the Jaccard index

$$\hat J(s,s') = J\big(K(s), K(s')\big) = \frac{|K(s) \cap K(s')|}{|K(s) \cup K(s')|}.$$

If the conditions of the lemma are satisfied, $s \circledast s'$ can be calculated in linear time by a simple scan through $s$ and $s'$ at the same time.

## Remarks

**The source's version.** Išerić, Alkan, Hach and Numanagić state: "Let $s$ and $s'$ be two paralog sequences that have been mutated under the assumptions of SD error model following the originating copy event. Also, assume that their shared $k$-mers were also shared before any mutation occurred. Then the ordered Jaccard index $\hat J(s,s')$ of $s$ and $s'$ is equal to the Jaccard index $J(K(s),K(s'))$." (Methods, "Putative SD detection", Lemma 1). Their proof notes that "all $k$-mers are colinear in their maximal matching because $s$ contains no repeated $k$-mers (an assumption made by the SD error model)", and they add: "If the conditions of Lemma 1 are satisfied, we can calculate $s \circledast s'$ in linear time by a simple scan through $s$ and $s'$ at the same time." They note: "The key assumption in Lemma 1—that two paralogs only share the $k$-mers that have not been mutated since the copy event—does not always hold in practice on real data." (Methods, "Putative SD detection"). Their SD error model includes: "Detection of duplicated regions within such a large error threshold is a challenging problem, as nearly any edit distance approximation technique with or without theoretical guarantees breaks down at such high levels of dissimilarity [11, 17], provided that this error is truly random. However, that is not the case: it has been previously shown [22] that the SD mutation process is an amalgamation of two independent mutation processes, namely the background point mutations (also known as paralogous sequence variants, or PSVs) and the large-scale block edits. As such, the overall error rate $\varepsilon$ can be expressed as a sum of two independent error rates, $\varepsilon_P$ (PSV mutation rate) and $\varepsilon_B$ (block edit rate), where only $\varepsilon_P$ is driven by a truly random mutation process." (Methods, "SD error model"). The source states Lemma 1 under its SD error model, which includes large-scale block edits; the statement above assumes order-preserving edits, and reads the shared $k$-mers as unmutated copies of the same ancestral occurrences.

## Depends on

- [Edit distance algorithm](../../../../../../ComputerScience/string-algorithms/edit-distance/edit-distance.md)
- [The k-mers of a string](../../../../sequencing-and-genome-assembly/de-bruijn-graph-genome-assembly/kmers.md)

## Expansion

Since $s$ has no repeated $k$-mers, each shared $k$-mer occurs once in $s$ and can be matched at most once, so $s \circledast s' \le |K(s) \cap K(s')|$. Conversely, every shared $k$-mer is an unmutated copy of one ancestral $k$-mer, so its positions in $s$ and $s'$ descend from the same ancestral position; point mutations and indels preserve the order of surviving ancestral positions, so all shared $k$-mers are matched colinearly. So under these hypotheses the two indices coincide, and lower bounds on the Jaccard index implied by the divergence threshold (used to seed SD candidates) transfer to $\hat J$, while the colinear version is cheaper to evaluate and less fooled by shuffled shared content. The lemma underlies fast SD detection and cross-species SD decomposition into elementary SDs and core duplicons.

## Sources

- H. Išerić, C. Alkan, F. Hach, I. Numanagić, "Fast characterization of segmental duplication structure in multiple genome assemblies", Algorithms for Molecular Biology 17:4 (2022), Methods: Definition 1, "SD error model", and "Putative SD detection" with Lemma 1 and its proof, <https://doi.org/10.1186/s13015-022-00210-2>, PMCID PMC8932185.
