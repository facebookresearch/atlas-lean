# The Moran process with a resident graph and a mutant graph

For real matrices $W_R$ and
$W_M$ on a finite vertex set $V$ and a real $r$, the matrix indexed by the sets of vertices whose
entry at $(S, T)$ is the sum of $f_S(u) / \sum_w f_S(w)$ times $w^M_{uv}$ if $u \in S$ and
$w^R_{uv}$ otherwise, over the ordered pairs $(u, v)$ of vertices for which the set
$S \cup \{v\}$ if $u \in S$, and $S \setminus \{v\}$ otherwise, is $T$
(`BdDbMoran.replacementMatrix`). Here $f_S(u)$ is $r$ for $u \in S$ and $1$ otherwise, and
$x / 0$ is read as $0$, which applies when the total fitness is $0$. When $W_R$ and $W_M$ are
row-stochastic, $r > 0$ and $V$ is nonempty, these entries are the probabilities of one step of
the Moran process in which the residents use the weights $W_R$ and the mutants the weights $W_M$:
a vertex $u$ is chosen with probability proportional to its fitness, and it places an offspring
of its own type on the vertex $v$ with probability $w^M_{uv}$ if it is a mutant and $w^R_{uv}$ if
it is a resident.

## Sources

- introduced here, for the two-graph Moran process of T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the version read), Section 2 (the process) and Section 5, Eq. (1) (its transition probabilities), which is stated there for the row-stochastic weight matrices of directed graphs and $r > 0$.
