# Lower bound on unique walk covers by imbalance

This page asks how few walks a unique walk cover of a bidirected graph (bigraph) can have. This number controls the minimum number of strings in a spectrum-preserving string set without repetitions. The answer is given in terms of the total imbalance of the graph.

**Setting.** A *bidirected graph* (bigraph) $G = (V, E, c)$ has arcs whose two ends each attach to a node with a sign, modeling DNA strands, and $c : V \to \{0, 1\}$ is the indicator of self-complemental nodes: $c(v) = 1$ marks a self-complemental node (a $(k-1)$-mer equal to its own reverse complement in a de Bruijn graph), which admits only incidences $v^{\odot}$, and $c(v) = 0$ marks a normal node, which admits only incidences $v^{\oplus}$ (forward) and $v^{\ominus}$ (reverse). For a normal node $v$ ($c(v) = 0$), its outdegree $\delta^+(v)$ and indegree $\delta^-(v)$ count arc ends leaving $v^{\oplus}$ and $v^{\ominus}$, and $\mathrm{imbalance}(v) = \delta^+(v) - \delta^-(v)$; for a self-complemental node ($c(v) = 1$), with degree $\delta(v)$ the number of its incidences $v^{\odot}$, $\mathrm{imbalance}(v) = 1$ if $\delta(v)$ is odd and $0$ otherwise. The imbalance of the graph is $\mathrm{imbalance}(G) = \sum_{v} |\mathrm{imbalance}(v)|$. A *walk* is a nonempty sequence of arcs, each traversed in either direction, in which each arc after the first leaves the node that the previous arc enters, by the incidence $v^{\neg d}$ when the previous arc enters it by $v^{d}$, where $\neg\oplus = \ominus$, $\neg\ominus = \oplus$ and $\neg\odot = \odot$; it starts at the node its first arc leaves and ends at the node its last arc enters. A *unique walk cover* is a set of walks using every arc exactly once (in either direction).

**Theorem.** Every unique walk cover of $G$ has at least $\mathrm{imbalance}(G)/2$ walks.

## Expansion

Surplus arc ends at an unbalanced node must be absorbed by walk endpoints; each walk has two endpoints, giving the bound. This is the bidirected analogue of the classical fact that a connected directed graph decomposes into $\max(1, \sum_v |\delta^+(v) - \delta^-(v)|/2)$ trails.

## Sources

- S. Schmidt and J. N. Alanko, "Eulertigs: minimum plain text representation of k-mer sets without repetitions in linear time", *Algorithms for Molecular Biology* (2023), Theorem 11. <https://doi.org/10.1186/s13015-023-00227-1> (PMC10318842)
