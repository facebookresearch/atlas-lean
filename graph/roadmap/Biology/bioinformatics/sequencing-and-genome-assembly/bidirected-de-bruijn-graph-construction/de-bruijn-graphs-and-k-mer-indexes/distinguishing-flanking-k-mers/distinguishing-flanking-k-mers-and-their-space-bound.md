# Distinguishing flanking k-mers

Let $\Sigma$ be an alphabet, any set of letters with decidable equality, let $k \ge 0$, and let $T$ (the targets) and $D$ (the D-list of background sequences) be finite lists of words over $\Sigma$. A **$k$-mer of $T$** is a word of length $k$ that occurs as a block of consecutive letters in some sequence of $T$; write $K_T$ for the finite set of $k$-mers of $T$.

For each sequence $s = s_0 s_1 \cdots s_{L-1}$ of $D$ and each position $p$ with $0 \le p$ and $p + k + 1 \le L$, the $(k+1)$-mer $s_p \cdots s_{p+k}$ gives an edge of the de Bruijn multigraph of $s$ of order $k + 1$, from its first $k$-mer $u = s_p \cdots s_{p+k-1}$ to its last $k$-mer $v = s_{p+1} \cdots s_{p+k}$. The **distinguishing flanking $k$-mers (DFKs)** of $T$ and $D$ form the finite set of words that contains $u$ for each such edge with $u \notin K_T$ and $v \in K_T$, contains $v$ for each such edge with $u \in K_T$ and $v \notin K_T$, and contains nothing else.

Sequences of $D$ with fewer than $k + 1$ letters give no edge. When $k = 0$ both ends of every edge are the empty word, so there is no DFK, and there is none either when $K_T$ is empty.

## Remarks

The source's claims beyond the statement above. "By default, the D-list is set to the genome FASTA file." (Introduction, third paragraph.)

"The D-list is incorporated into the index by finding all sequences, $k$ base-pairs or longer, that occur in both the D-list and the target transcriptome. The first $k$-mer upstream and the first $k$-mer downstream of each such common sequence in the D-list are added to the index-colored de Bruijn graph (dBG). We refer to these new vertices in the graph as DFKs (Algorithm 1). The DFK vertices are left uncolored in the index, such that during quantification, reads that contain them will be masked out, and go unaligned." (Materials and methods, "The D-list", first paragraph.)

"By finding all ambiguous $k$-mers in the mRNA index, and adding any distinguishing flanking genome $k$-mers to the index, the read will be masked from mapping to an mRNA transcript." (Materials and methods, "The D-list", second paragraph.) The source says this of the read in its illustration and gives no proof.

"Our method is distinct in that it incorporates only the minimum amount of data, required to disambiguate common sequences, into the index while still adhering strictly to the principles of $k$-mer based pseudoalignment." (Materials and methods, "The D-list", third paragraph.) The source gives no proof of this minimality.

"A sequence $s$ is a string of symbols drawn from an alphabet $\Sigma = \{A, T, C, G\}$." and "For expository purposes, the algorithm is described such that $U$ is a nonbidirected cdBG (i.e. the $k$-mers and their reverse complements are *not* represented identically). However, in practice each $k$-mer and its reverse complement are represented as a single canonical $k$-mer (the lexicographic minimum of the $k$-mer and its reverse complement). Additionally, for simplicity, we define DFKs and describe the algorithm only for single overhangs." (Materials and methods, "Generating DFKs", first paragraph.)

"Lemma 1. The worst case space complexity of DFKs is $O(\min(N_k, M_k))$ where $N_k$ is the number of unique $k$-mers in the dBG and $M_k$ is the number of unique $k$-mers in the D-list." (Materials and methods, "Generating DFKs", Lemma 1.)

"Reads that span an exon–exon junction must originate from a completely or partially processed mRNA (which we call “mature”), whereas reads containing sequence unique to an intron must originate from a completely unprocessed or partially processed mRNA (which we call “nascent”). However there are many reads for which it is impossible to know whether they originated from an unprocessed or processed transcript (hence, are ambiguous) (Figure 2)." (Introduction, fourth paragraph.)

"The --sum options for the nac index represent the various ways the N, M and A matrices can be summed up (i.e. using M + A for “cell” and N + A for “nucleus” or N + A + M for “total”)." (Figure 2, caption.)

See also [Distinguishing flanking k-mers flank maximal shared substrings](../../mem-distinguishing-flanking-kmers-iff-fl.md), [Distinguishing flanking k-mers number at most min(8 N_k, M_k)](../../card-distinguishing-flanking-kmers-le-of.md), [Distinguishing flanking k-mers over q letters number at most min(2q N_k, M_k)](../../card-distinguishing-flanking-kmers-le.md), [Mature, nascent and ambiguous classes of compatible reads](../../read-class-spec.md) and [The total RNA count counts the reads compatible with the gene](../../combined-count-total.md).

## Sources

- D. K. Sullivan, K. E. Hjörleifsson, N. P. Swarna, C. Oakes, G. Holley, P. Melsted, L. Pachter, "Accurate quantification of nascent and mature RNAs from single-cell and single-nucleus RNA-seq", Nucleic Acids Research 53(1) (2025) gkae1137, Introduction, Materials and methods ("The D-list", "Generating DFKs", Algorithm 1, Lemma 1) and Figure 2, <https://doi.org/10.1093/nar/gkae1137>, PMCID PMC11724275.
