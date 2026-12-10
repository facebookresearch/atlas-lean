# k-mapability map of a sequence

This page defines the $k$-mapability map of a sequence with respect to a genome. The map is the profile of mapability values along the sequence for a fixed $k$-mer length and mismatch tolerance. It is used to precompute repeat information for a genomic region.

**Definition.** Let $G$ be a genome (a string, or a set of strings) and $s$ a sequence. For an integer $m \ge 0$ and a sequence $t$, the mapability $M(t, G, m)$ is the total number of occurrences in $G$ of the sequences of length $|t|$ within Hamming distance $m$ of $t$ (the Hamming distance is the number of positions at which two same-length sequences differ). Let $s_{[a,b)}$ be the substring of $s$ from position $a$ to $b - 1$ (0-based). For $k \ge 1$, the *$k$-mapability map* of $s$ lists the mapability of each $k$-mer of $s$ in order:
$$MM(s, G, k, m) = \bigl[M(s_{[0,k)}, G, m),\ M(s_{[1,k+1)}, G, m),\ \dots\bigr].$$

## Sources

- J. Du, R. D. Bjornson, Z. D. Zhang, Y. Kong, M. Snyder, M. B. Gerstein, "Integrating sequencing technologies in personal genomics: optimal low cost reconstruction of structural variants", PLoS Computational Biology 5 (2009) e1000432, Materials and Methods, section "The mapability data", Definition 2, <https://doi.org/10.1371/journal.pcbi.1000432> (PMC2700963).
