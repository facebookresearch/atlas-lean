# Mapability function of a sequence in a genome

This page defines the mapability of a sequence in a genome. It counts how often the sequence, or a sequence close to it, occurs in the genome. It is the basic quantity used to measure repeats when simulating read mapping and assembly.

**Definition.** Let $G$ be a genome (a string, or a set of strings) and $s$ a sequence of length $|s|$. For two sequences $s, s'$ of the same length, $\mathrm{mismatch}(s, s')$ is their Hamming distance, the number of positions at which they differ. For an integer $m \ge 0$ let $S_m(s) = \{s' : |s'| = |s|,\ \mathrm{mismatch}(s, s') \le m\}$ be the set of same-length sequences within Hamming distance $m$ of $s$. The *mapability* of $s$ in $G$ is
$$M(s, G, m) = \sum_{s' \in S_m(s)} \#\{\text{occurrences of } s' \text{ in } G\}, \qquad M(s, G) := M(s, G, 0),$$
so $M(s, G)$ counts exact occurrences.

## Sources

- J. Du, R. D. Bjornson, Z. D. Zhang, Y. Kong, M. Snyder, M. B. Gerstein, "Integrating sequencing technologies in personal genomics: optimal low cost reconstruction of structural variants", PLoS Computational Biology 5 (2009) e1000432, Materials and Methods, section "The mapability data", Definition 1, <https://doi.org/10.1371/journal.pcbi.1000432> (PMC2700963).
