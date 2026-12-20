# Left-right Cayley expander code

For a group $G$, a labelled symmetric generating family
$(g_i)_{i < r}$ of $G$ and a linear code $C \subseteq \mathbb{F}_2^r$, the code of all functions $f$
from the squares of the left-right Cayley complex to $\mathbb{F}_2$ such that, for every $g \in G$,
every row and every column of the local view $(i, j) \mapsto f([g, i, j])$ lies in $C$, where
$[g, i, j]$ is the square with corners $g$, $g_i g$, $g g_j$ and $g_i g g_j$.

## Sources

- Definition 3.2 of I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*, arXiv:2207.11929v1, with the same family on both sides.
