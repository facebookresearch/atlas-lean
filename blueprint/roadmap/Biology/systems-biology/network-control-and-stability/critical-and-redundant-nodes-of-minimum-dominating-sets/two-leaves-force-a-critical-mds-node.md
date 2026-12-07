# Two leaves force a critical MDS node

This page gives a local test, based only on the degrees of a node's neighbours, for deciding that the node lies in every minimum dominating set of a graph. The test is used as a pre-processing rule when the nodes of a network, such as a protein interaction network, are classified by their role in network control.

**Setting.** Let $G = (V, E)$ be a finite simple undirected graph, for example a protein interaction network. A *neighbour* of a node $v$ is a node adjacent to $v$, and the *degree* of a node is its number of neighbours. A node of degree $1$ is a *leaf*. A set $M \subseteq V$ is *dominating* if every node is in $M$ or adjacent to a node of $M$. A *minimum dominating set* (MDS) is a dominating set whose size is the domination number of $G$, that is, the smallest size of a dominating set of $G$. Over the family of all MDSs of $G$, a node $v$ is *critical* if $v$ belongs to every MDS.

**Proposition.** If a node $v$ has two or more neighbours of degree $1$, then $v$ is critical.

## Depends on

- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md)
- [Domination number](../../../../GraphTheory/independence-and-domination/dominating-sets/domination-number.md)

## Proof depends on

- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md)
- [Domination number](../../../../GraphTheory/independence-and-domination/dominating-sets/domination-number.md)

## Expansion

Let $u_1, u_2$ be leaves attached to $v$ and suppose an MDS $M$ omits $v$. The only node that can dominate $u_r$ other than $u_r$ itself is $v$, so $u_1, u_2 \in M$. Then $M' = (M \setminus \{u_1, u_2\}) \cup \{v\}$ still dominates: $v$ dominates itself, $u_1$, $u_2$, and every node formerly dominated by $u_1$ or $u_2$ is one of $u_1$, $u_2$, $v$. But $|M'| = |M| - 1$, contradicting minimality.

## Sources

- M. Ishitsuka, T. Akutsu, J. C. Nacher, "Critical controllability in proteome-wide protein interaction network integrating transcriptome", Scientific Reports 6 (2016) 23541, Methods: Proposition 2.2 (critical proposition, quoted from earlier work of Nacher and Akutsu), <https://doi.org/10.1038/srep23541>, PMCID PMC4819195.
