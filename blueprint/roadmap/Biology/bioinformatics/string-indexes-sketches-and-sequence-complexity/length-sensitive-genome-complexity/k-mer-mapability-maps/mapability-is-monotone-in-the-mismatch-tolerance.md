# Mapability is monotone in the mismatch tolerance

This page asks how the mapability of a fixed sequence in a genome changes when the number of allowed mismatches changes.

**Setting.** Let $G$ be a genome (a string, or a set of strings) and $s$ a sequence of length $|s|$. For two sequences of the same length, $\mathrm{mismatch}(s, s')$ is their Hamming distance, the number of positions at which they differ. For an integer $m \ge 0$ let $S_m(s) = \{s' : |s'| = |s|,\ \mathrm{mismatch}(s, s') \le m\}$ be the set of same-length sequences within Hamming distance $m$ of $s$. The *mapability* of $s$ in $G$ is
$$M(s, G, m) = \sum_{s' \in S_m(s)} \#\{\text{occurrences of } s' \text{ in } G\}.$$

**Lemma.** Let $m$ and $m'$ be non-negative integers. If $m > m'$, then $M(s, G, m) \ge M(s, G, m')$.

## Expansion

The lemma holds because $S_{m'}(s) \subseteq S_m(s)$.

## Sources

- J. Du, R. D. Bjornson, Z. D. Zhang, Y. Kong, M. Snyder, M. B. Gerstein, "Integrating sequencing technologies in personal genomics: optimal low cost reconstruction of structural variants", PLoS Computational Biology 5 (2009) e1000432, Materials and Methods, section "The mapability data", Lemma 2, <https://doi.org/10.1371/journal.pcbi.1000432> (PMC2700963).
