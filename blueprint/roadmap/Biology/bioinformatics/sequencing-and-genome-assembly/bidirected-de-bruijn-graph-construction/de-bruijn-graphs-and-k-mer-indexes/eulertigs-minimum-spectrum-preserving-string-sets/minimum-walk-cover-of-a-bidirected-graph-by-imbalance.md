# Minimum walk cover of a bidirected graph by imbalance

**Setting.** A *bidirected graph* (bigraph) $G = (V, E, c)$ has arcs whose two ends each attach to a node with a sign, modeling DNA strands, and $c : V \to \{0, 1\}$ is the indicator of self-complemental nodes: $c(v) = 1$ marks a self-complemental node (a $(k-1)$-mer equal to its own reverse complement in a de Bruijn graph), which admits only incidences $v^{\odot}$, and $c(v) = 0$ marks a normal node, which admits only incidences $v^{\oplus}$ (forward) and $v^{\ominus}$ (reverse). For a normal node $v$ ($c(v) = 0$), its outdegree $\delta^+(v)$ and indegree $\delta^-(v)$ count arc ends leaving $v^{\oplus}$ and $v^{\ominus}$, and $\mathrm{imbalance}(v) = \delta^+(v) - \delta^-(v)$; for a self-complemental node ($c(v) = 1$), with degree $\delta(v)$ the number of its incidences $v^{\odot}$, $\mathrm{imbalance}(v) = 1$ if $\delta(v)$ is odd and $0$ otherwise. The imbalance of the graph is $\mathrm{imbalance}(G) = \sum_{v} |\mathrm{imbalance}(v)|$. A *unique walk cover* is a set of walks using every arc exactly once (in either direction).

**Results.**

1. $\mathrm{imbalance}(G)$ is even.
2. In any unique walk cover, (number of walks starting at $v$) $+$ (number of walks ending at $v$) $\ge |\mathrm{imbalance}(v)|$, a walk that starts and ends at $v$ counting twice. (The source's Lemma 9 is printed in the form "either at least $|\mathrm{imbalance}(v)|$ walks start in $v$, or at least $|\mathrm{imbalance}(v)|$ walks end in $v$", which fails: for a normal node $v$ with exactly two arcs, both attached at $v^{\oplus}$ and leading to distinct nodes, $\mathrm{imbalance}(v) = 2$, and the unique walk cover made of the first arc traversed away from $v$ and the second traversed towards $v$ has one walk starting and one walk ending at $v$. Its proof gives the sum form stated here.)
3. Every unique walk cover of $G$ has at least $\mathrm{imbalance}(G)/2$ walks.
4. A connected bigraph can be made Eulerian (all imbalances zero) by inserting arcs between unbalanced nodes in $O(|V| + |E|)$ time, choosing the arcs by $c$: a node with $c(v) = 1$ and odd degree receives one inserted arc end $v^{\odot}$, and a node with $c(v) = 0$ and imbalance $i \ne 0$ receives $|i|$ inserted arc ends of the sign that cancels it; and a Eulerian cycle of a connected Eulerian bigraph can be found in $O(|V| + |E|)$ time. Breaking the cycle at the inserted arcs gives a walk cover with $\max\bigl(1, \mathrm{imbalance}(G)/2\bigr)$ walks, which is minimum.

## Proof depends on

- [Euler circuit criterion for directed multigraphs](../../../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/hierholzer-s-algorithm-for-euler-circuits/exists-is-euler-circuit-iff.md)
- [Hierholzer's algorithm finds Euler circuits in directed multigraphs](../../../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/hierholzer-s-algorithm-for-euler-circuits/hierholzer-is-euler-circuit.md)

## Expansion

Adding or removing an arc changes the imbalance of two nodes by one or of one node by two, so parity is preserved from the empty graph. A walk passing through $v$ uses one in-end and one out-end, so surplus arc ends at an unbalanced node must be absorbed by walk endpoints; each walk has two endpoints, giving the bound. This is the bidirected analogue of the classical fact that a connected directed graph decomposes into $\max(1, \sum_v |\delta^+(v) - \delta^-(v)|/2)$ trails.

## Sources

- S. Schmidt and J. N. Alanko, "Eulertigs: minimum plain text representation of k-mer sets without repetitions in linear time", *Algorithms for Molecular Biology* (2023), Preliminaries (bidirected graphs, imbalance), Lemma 9, Definition 10, Theorem 11, Lemma 13 and Theorems 16 and 19. <https://doi.org/10.1186/s13015-023-00227-1> (PMC10318842)
