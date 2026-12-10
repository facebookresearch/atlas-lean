# Mapability is monotone under taking substrings

This page compares how often a sequence and a substring of it occur in a genome. It also asks when the two counts are equal. The question underlies deciding whether an overlap between sequencing reads identifies a unique place in the genome.

**Setting.** Let $G$ be a genome (a string, or a set of strings) and $s$ a sequence. The mapability $M(s, G)$ of $s$ in $G$ with no mismatches is the number of exact occurrences of $s$ in $G$.

**Lemma.** If $s'$ is a substring of $s$, then $M(s, G) \le M(s', G)$. When $s'$ occurs exactly once inside $s$, equality holds iff every occurrence of $s'$ in $G$ lies inside an occurrence of $s$.

## Expansion

Every occurrence of $s$ contains an occurrence of $s'$ at the fixed offset where $s'$ sits inside $s$, so occurrences of $s$ inject into occurrences of $s'$. Equality means the injection is onto, i.e. no copy of $s'$ lies outside a copy of $s$.

## Sources

- J. Du, R. D. Bjornson, Z. D. Zhang, Y. Kong, M. Snyder, M. B. Gerstein, "Integrating sequencing technologies in personal genomics: optimal low cost reconstruction of structural variants", PLoS Computational Biology 5 (2009) e1000432, Materials and Methods, section "The mapability data", Lemma 1, <https://doi.org/10.1371/journal.pcbi.1000432> (PMC2700963).
