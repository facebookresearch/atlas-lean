# Coverage indicator of a gene set

For a binary mutation matrix $M$ over genes $G$ and $m$
patients ($M_{g,j} = 1$ when gene $g$ is mutated in patient $j$) and a set $S \subseteq G$ of
genes, $x^S_j = 1$ when at least one gene of $S$ is mutated in patient $j$, and $x^S_j = 0$
otherwise. A patient mutated in several genes of $S$ counts once: $x^S$ is the indicator of a
union of patient sets.

## Sources

- Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148), Section 2.1, the vector $x^S$ and the populations $P_1^S$ and $P_0^S$.
