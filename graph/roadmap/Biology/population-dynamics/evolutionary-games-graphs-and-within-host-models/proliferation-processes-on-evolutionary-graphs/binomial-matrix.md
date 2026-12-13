# Transition matrix of binomial proliferation on a graph

A state is the set $S$ of the
vertices of the finite simple graph $G$ that hold mutants; the other vertices hold residents. The
individual at $v$ has fitness $f_S(v) = r$ if $v \in S$ and $f_S(v) = 1$ otherwise, and
$F_S = \sum_w f_S(w)$. The entry at $(S, T)$ is the sum over the vertices $v$ of $f_S(v) / F_S$
times
- for a resident $v \notin S$, the sum of $q(v, u)$ over the vertices $u$ with
  $S \setminus \{u\} = T$, where $q(v, u) = 1 / \deg v$ for each neighbour $u$ of $v$ and $0$ for
  the other vertices, except that a vertex $v$ with no neighbour has $q(v, v) = 1$
  (`BirthDeathMoran.dispersal`);
- for a mutant $v \in S$, the sum of $p^{|A|} (1 - p)^{\deg v - |A|}$ over the sets $A$ of
  neighbours of $v$ with $S \cup A = T$,

with $x / 0$ read as $0$ and, in the weights at $p = 0$ and $p = 1$, $0^0$ read as $1$. When
$r > 0$, $0 \le p \le 1$, $G$ has a vertex and no vertex of $G$ is isolated, these are the
probabilities of one step of the source's process: a vertex is chosen with probability proportional
to its fitness; a chosen resident replaces a uniformly random neighbour by a resident; a chosen
mutant turns each of its neighbours into a mutant with probability $p$, independently.

## Sources

- introduced here, for binomial proliferation of F. Alcalde Cuesta, G. Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for evolutionary processes on graphs", R. Soc. Open Sci. 13 (2026) 260131, numbering of arXiv:2601.09737v1 (the version read), Section 2, which is stated there for a connected undirected graph, $r > 0$ and $p \in [0, 1]$.
