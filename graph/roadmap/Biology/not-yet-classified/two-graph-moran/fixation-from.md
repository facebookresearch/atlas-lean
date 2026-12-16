# Fixation probability from a set of mutants

For real matrices $W_R$ and $W_M$ on a finite
vertex set $V$, a real $r$ and a set $S$ of vertices, the limit as $n \to \infty$ of the entry
$P^n(S, V)$ of the power $P^n$ of the matrix $P$ (`transitionMatrix WR WM r`) at the whole vertex
set (`BdDbMoran.fixationProbFrom`), with an unspecified value where the limit does not exist. When
$W_R$ and $W_M$ are row-stochastic, $r > 0$ and $V$ is nonempty, $P$ is a stochastic matrix under
which $V$ is absorbing, $P^n(S, V)$ is the probability that every vertex holds a mutant after $n$
steps, and the limit is the probability that the mutants started from $S$ take over.

## Sources

- introduced here, for the probability $f(S)$ of fixation from the mutant set $S$ of T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the version read), Section 2, which is stated there for the row-stochastic weight matrices of strongly connected directed graphs and $r > 0$.
