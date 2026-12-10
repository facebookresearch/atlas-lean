# Linear time of the FSG overlap phase

This page concerns the first phase of the FSG string graph algorithm. That phase finds all overlaps between sequencing reads by way of potential overlaps. The page asks how long this phase takes.

**Setting.** Let $R$ be a set of $n$ reads of length $m$ over a constant alphabet $\Sigma$, each terminated by a sentinel. Read $r_i$ *overlaps* $r_j$ if a nonempty suffix $\beta$ of $r_i$ is a prefix of $r_j$: $r_i = \alpha\beta$, $r_j = \beta\gamma$, and $\beta$ is the overlap. A **potential overlap** is a nonempty string $\beta^*$ that is a proper suffix of some read $r_i=\alpha\beta^*$ ($\alpha\ne\varepsilon$, where $\varepsilon$ is the empty string). It must also occur in some read $r_j=\gamma\beta^*\delta$ with $\delta\ne\varepsilon$, i.e. as a substring that is not a suffix.

**Overlap phase.** The overlap phase of the FSG algorithm first builds the potential overlaps of length one. It then grows them by prepending characters. For a potential overlap $\beta^*$ and a character $c\in\Sigma$, the string $c\beta^*$ is kept when it is a suffix of some read and occurs in the reads more often than as a suffix. Each potential overlap that is a prefix of some read is an overlap $\beta$, and the phase outputs the set of reads with prefix $\beta$. The FM-index of $R$ answers in constant time how many reads have a given suffix or prefix, and how often a string occurs.

**Theorem.** The overlap phase takes $O(nm)$ time, one constant-time step per potential overlap, of which there are $O(nm)$ suffixes.

## Expansion

Backward search in the FM-index enumerates, for each candidate overlap $\beta$, the interval of reads beginning with $\beta$ (via the sentinel-terminated suffixes) and the interval of suffixes ending reads with $\beta$. It does so in time proportional to $|\beta|$ and incrementally in $\beta$.

## Sources

- Paola Bonizzoni, Gianluca Della Vedova, Yuri Pirola, Marco Previtali and Raffaella Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587 (2016), Section 4 (complexity analysis, time of the overlap-graph algorithm), <https://doi.org/10.48550/arXiv.1604.03587>.
