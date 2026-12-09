# Two-patch persistence in a periodic environment

This page considers a source patch and a sink patch whose mean offspring numbers alternate periodically between two environmental states. It asks for a necessary and sufficient condition, in terms of these means and the dispersal probabilities, for the metapopulation to persist.

**Model.** There are two patches, a source $1$ and a sink $2$. An individual in patch $i$ has a random number $N_i$ of offspring with $\mathbb E[N_i\log^+N_i] < \infty$ (where $\log^+x = \max(\log x, 0)$). Each offspring independently lands in patch $j$ with probability $d_{ij}$, with $p = d_{12}$, $1-p = d_{11}$, $q = d_{21}$ and $1-q = d_{22}$. Assume the dispersal chain $D = (d_{ij})$ is irreducible and aperiodic, and exclude the degenerate case of exactly one offspring a.s. in patch $1$.

The environment alternates at each generation between two states $e_1, e_2$, and it affects reproduction but not dispersal. Conditional on the environment, individuals reproduce independently. The mean offspring numbers are $M_1, M_2$ in the source and $m_1, m_2$ in the sink, in environments $e_1, e_2$ respectively. The numbers $Z^{(i)}_n$ of individuals in patch $i$ at generation $n$ form a branching process in varying environment, and the two-generation process $(Z_{2n})$ is a two-type Galton–Watson process.

**Theorem.** The population persists with positive probability if and only if

$$M_1M_2(1-p)^2 + (M_1m_2 + m_1M_2)\,pq + m_1m_2(1-q)^2 > \min\big(2,\ 1 + M_1M_2m_1m_2(1-p-q)^2\big).$$

## Expansion

The proof applies the Perron root criterion to the mean matrix of the two-generation process $(Z_{2n})$. The largest eigenvalue of a $2\times2$ matrix exceeds $1$ iff the trace exceeds $\min(2, 1 + \det)$.

## Sources

- Vincent Bansaye, Amaury Lambert, "Past, growth and persistence of source-sink metapopulations", arXiv (2011). Theorem 4.1. <https://doi.org/10.48550/arXiv.1111.2535>. Published version: "New approaches to source–sink metapopulations decoupling demography and dispersal", Theoretical Population Biology 88 (2013), 31–46, <https://doi.org/10.1016/j.tpb.2013.06.003>; the locator above refers to the arXiv version.
