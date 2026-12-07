# Imbalance of a bidirected graph is even

This page concerns the total imbalance of a bidirected graph (bigraph). A bigraph models DNA de Bruijn graphs with reverse complements, and its total imbalance is the sum over its nodes of the absolute imbalance of each node. The page records the parity of this total.

**Setting.** A *bidirected graph* (bigraph) $G = (V, E, c)$ has arcs whose two ends each attach to a node with a sign, modeling DNA strands, and $c : V \to \{0, 1\}$ is the indicator of self-complemental nodes: $c(v) = 1$ marks a self-complemental node (a $(k-1)$-mer equal to its own reverse complement in a de Bruijn graph), which admits only incidences $v^{\odot}$, and $c(v) = 0$ marks a normal node, which admits only incidences $v^{\oplus}$ (forward) and $v^{\ominus}$ (reverse). For a normal node $v$ ($c(v) = 0$), its outdegree $\delta^+(v)$ and indegree $\delta^-(v)$ count arc ends leaving $v^{\oplus}$ and $v^{\ominus}$, and $\mathrm{imbalance}(v) = \delta^+(v) - \delta^-(v)$; for a self-complemental node ($c(v) = 1$), with degree $\delta(v)$ the number of its incidences $v^{\odot}$, $\mathrm{imbalance}(v) = 1$ if $\delta(v)$ is odd and $0$ otherwise. The imbalance of the graph is $\mathrm{imbalance}(G) = \sum_{v} |\mathrm{imbalance}(v)|$.

**Lemma.** $\mathrm{imbalance}(G)$ is even.

## Expansion

Adding or removing an arc changes the imbalance of two nodes by one or of one node by two, so parity is preserved from the empty graph.

## Sources

- S. Schmidt and J. N. Alanko, "Eulertigs: minimum plain text representation of k-mer sets without repetitions in linear time", *Algorithms for Molecular Biology* (2023), Lemma 13. <https://doi.org/10.1186/s13015-023-00227-1> (PMC10318842)
