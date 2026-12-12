# Ordered Jaccard index equals the k-mer Jaccard index for paralogs

Let $a$ be an ancestral sequence, and let $e_1$ and $e_2$ be mutation histories, lists of [single-letter substitutions, insertions and deletions](point-edit.md), producing its two copies $s_1$ and $s_2$ by [applying each history to $a$](apply-all.md). For a string $s$ let $K(s)$ be its [set of $k$-mers](kmer-set.md), let $s \circledast s'$ be the [size of a maximum colinear $k$-mer matching](ordered-kmer-match.md) between $s$ and $s'$, and let $\hat J(s, s') = (s \circledast s') / |K(s) \cup K(s')|$ be their [ordered Jaccard index](ordered-kmer-jaccard.md) (read as $0$ when both $k$-mer sets are empty).

**Lemma.** Suppose that neither $s_1$ nor $s_2$ has a repeated $k$-mer, and that every $k$-mer shared by $s_1$ and $s_2$ is an [unmutated copy of one ancestral $k$-mer in both copies](shared-kmers-unmutated.md): it occurs at positions of $s_1$ and $s_2$ whose letters descend, through the two histories, from the letters of one occurrence of it in $a$. Then the ordered Jaccard index of $s_1$ and $s_2$ equals their Jaccard index:

$$\hat J(s_1, s_2) = J\big(K(s_1), K(s_2)\big) = \frac{|K(s_1) \cap K(s_2)|}{|K(s_1) \cup K(s_2)|}.$$

## Remarks

Under the same hypotheses the [maximum colinear $k$-mer matching counts the shared $k$-mers](ordered-kmer-match-eq-card-inter.md), $s_1 \circledast s_2 = |K(s_1) \cap K(s_2)|$, and a [linear scan computes it](scan-kmers-eq-ordered-kmer-match.md) in at most $|s_1| + |s_2| + 2$ steps.

The source's claims beyond the statement above. Išerić, Alkan, Hach and Numanagić state: "Let $s$ and $s'$ be two paralog sequences that have been mutated under the assumptions of SD error model following the originating copy event. Also, assume that their shared $k$-mers were also shared before any mutation occurred. Then the ordered Jaccard index $\hat J(s,s')$ of $s$ and $s'$ is equal to the Jaccard index $J(K(s),K(s'))$." (Methods, "Putative SD detection", Lemma 1). Their proof notes that "all $k$-mers are colinear in their maximal matching because $s$ contains no repeated $k$-mers (an assumption made by the SD error model)" (ibid., proof of Lemma 1). They write that "the lower bound $\tau$ in Eq. 1 equally holds for $\hat J$ as well (a direct consequence of Lemma 1)" and that "The key assumption in Lemma 1—that two paralogs only share the $k$-mers that have not been mutated since the copy event—does not always hold in practice on real data." (ibid.). Their SD error model states: "the SD mutation process is an amalgamation of two independent mutation processes, namely the background point mutations (also known as paralogous sequence variants, or PSVs) and the large-scale block edits." (Methods, "SD error model").

## Sources

- H. Išerić, C. Alkan, F. Hach, I. Numanagić, "Fast characterization of segmental duplication structure in multiple genome assemblies", Algorithms for Molecular Biology 17:4 (2022), Methods: Definition 1, "SD error model", and "Putative SD detection" with Lemma 1 and its proof, <https://doi.org/10.1186/s13015-022-00210-2>, PMCID PMC8932185.
