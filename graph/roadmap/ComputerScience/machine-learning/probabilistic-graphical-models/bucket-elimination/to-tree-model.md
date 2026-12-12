# Tree model of a network with evidence

For a Bayesian network $b$ on the nodes
$0, \dots, n$, a choice $p(k + 1) \in \{0, \dots, k\}$ of one parent of each node $k + 1$, and
observed nodes $E$ with values $e$: the pairwise tree model on the vertices $0, \dots, n$ in
which vertex $k + 1$ has parent $p(k + 1)$; the unary factor of vertex $i$ at value $a$ is the
table entry of node $0$ at $a$ when $i = 0$ (and $1$ otherwise), times $1[a = e_i]$ when
$i \in E$; and the factor of the edge between $k + 1$ and its parent at values $a$, $c$ is the
table entry of node $k + 1$ at $a$ when its parents take the value $c$.
