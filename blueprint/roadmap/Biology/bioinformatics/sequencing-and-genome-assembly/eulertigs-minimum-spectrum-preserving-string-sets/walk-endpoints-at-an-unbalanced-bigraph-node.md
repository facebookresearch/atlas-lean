# Walk endpoints at an unbalanced bigraph node

This page concerns a unique walk cover of a bidirected graph (bigraph), which is a set of walks that uses every arc once. It asks how many of these walks must start or end at a single node, compared with the imbalance of that node.

**Setting.** A *bidirected graph* (bigraph) $G = (V, E, c)$ has arcs whose two ends each attach to a node with a sign, modeling DNA strands, and $c : V \to \{0, 1\}$ is the indicator of self-complemental nodes: $c(v) = 1$ marks a self-complemental node (a $(k-1)$-mer equal to its own reverse complement in a de Bruijn graph), which admits only incidences $v^{\odot}$, and $c(v) = 0$ marks a normal node, which admits only incidences $v^{\oplus}$ (forward) and $v^{\ominus}$ (reverse). For a normal node $v$ ($c(v) = 0$), its outdegree $\delta^+(v)$ and indegree $\delta^-(v)$ count arc ends leaving $v^{\oplus}$ and $v^{\ominus}$, and $\mathrm{imbalance}(v) = \delta^+(v) - \delta^-(v)$; for a self-complemental node ($c(v) = 1$), with degree $\delta(v)$ the number of its incidences $v^{\odot}$, $\mathrm{imbalance}(v) = 1$ if $\delta(v)$ is odd and $0$ otherwise. A *walk* is a nonempty sequence of arcs, each traversed in either direction, in which each arc after the first leaves the node that the previous arc enters, by the incidence $v^{\neg d}$ when the previous arc enters it by $v^{d}$, where $\neg\oplus = \ominus$, $\neg\ominus = \oplus$ and $\neg\odot = \odot$; it starts at the node its first arc leaves and ends at the node its last arc enters. A *unique walk cover* is a set of walks using every arc exactly once (in either direction).

**Lemma.** Let $v$ be a node of $G$. In any unique walk cover, (number of walks starting at $v$) $+$ (number of walks ending at $v$) $\ge |\mathrm{imbalance}(v)|$, a walk that starts and ends at $v$ counting twice.

## Comparison with the source

The source's Lemma 9 is printed in the form "either at least $|\mathrm{imbalance}(v)|$ walks start in $v$, or at least $|\mathrm{imbalance}(v)|$ walks end in $v$", which fails: for a normal node $v$ with exactly two arcs, both attached at $v^{\oplus}$ and leading to distinct nodes, $\mathrm{imbalance}(v) = 2$, and the unique walk cover made of the first arc traversed away from $v$ and the second traversed towards $v$ has one walk starting and one walk ending at $v$. Its proof gives the sum form stated in the lemma above.

## Expansion

A walk passing through $v$ uses one in-end and one out-end, so surplus arc ends at an unbalanced node must be absorbed by walk endpoints.

## Sources

- S. Schmidt and J. N. Alanko, "Eulertigs: minimum plain text representation of k-mer sets without repetitions in linear time", *Algorithms for Molecular Biology* (2023), Lemma 9. <https://doi.org/10.1186/s13015-023-00227-1> (PMC10318842)
