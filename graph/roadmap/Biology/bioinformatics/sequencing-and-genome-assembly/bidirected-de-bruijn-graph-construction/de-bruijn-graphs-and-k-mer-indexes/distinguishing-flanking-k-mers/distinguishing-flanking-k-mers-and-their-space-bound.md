# Distinguishing flanking k-mers

Let $\Sigma$ be an alphabet, any set of letters with decidable equality, let $k \ge 0$, and let $T$ (the targets) and $D$ (the D-list of background sequences) be finite lists of words over $\Sigma$. A **$k$-mer of $T$** is a word of length $k$ that occurs as a block of consecutive letters in some sequence of $T$; write $K_T$ for the finite set of $k$-mers of $T$.

For each sequence $s = s_0 s_1 \cdots s_{L-1}$ of $D$ and each position $p$ with $0 \le p$ and $p + k + 1 \le L$, the $(k+1)$-mer $s_p \cdots s_{p+k}$ gives an edge of the de Bruijn multigraph of $s$ of order $k + 1$, from its first $k$-mer $u = s_p \cdots s_{p+k-1}$ to its last $k$-mer $v = s_{p+1} \cdots s_{p+k}$. The **distinguishing flanking $k$-mers (DFKs)** of $T$ and $D$ form the finite set of words that contains $u$ for each such edge with $u \notin K_T$ and $v \in K_T$, contains $v$ for each such edge with $u \in K_T$ and $v \notin K_T$, and contains nothing else.

Sequences of $D$ with fewer than $k + 1$ letters give no edge. When $k = 0$ both ends of every edge are the empty word, so there is no DFK, and there is none either when $K_T$ is empty.

## Remarks

See also [Distinguishing flanking k-mers flank maximal shared substrings](../../mem-distinguishing-flanking-kmers-iff-fl.md), [Distinguishing flanking k-mers number at most min(8 N_k, M_k)](../../card-distinguishing-flanking-kmers-le-of.md), [Distinguishing flanking k-mers over q letters number at most min(2q N_k, M_k)](../../card-distinguishing-flanking-kmers-le.md), [Mature, nascent and ambiguous classes of compatible reads](../../read-class-spec.md) and [The total RNA count counts the reads compatible with the gene](../../combined-count-total.md).

## Sources

- D. K. Sullivan, K. E. Hjörleifsson, N. P. Swarna, C. Oakes, G. Holley, P. Melsted, L. Pachter, "Accurate quantification of nascent and mature RNAs from single-cell and single-nucleus RNA-seq", Nucleic Acids Research 53(1) (2025) gkae1137, Introduction, Materials and methods ("The D-list", "Generating DFKs", Algorithm 1, Lemma 1) and Figure 2, <https://doi.org/10.1093/nar/gkae1137>, PMCID PMC11724275.
