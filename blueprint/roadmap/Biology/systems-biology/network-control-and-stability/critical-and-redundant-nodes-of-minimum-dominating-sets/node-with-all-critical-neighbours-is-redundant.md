# Node with all critical neighbours is redundant

This page gives a local test, based only on the control roles of a node's neighbours, for deciding that the node lies in no minimum dominating set of a graph. The test is used as a pre-processing rule when the nodes of a network, such as a protein interaction network, are classified by their role in network control.

**Setting.** Let $G = (V, E)$ be a finite simple undirected graph, for example a protein interaction network. A *neighbour* of a node $v$ is a node adjacent to $v$. A set $M \subseteq V$ is *dominating* if every node is in $M$ or adjacent to a node of $M$. A *minimum dominating set* (MDS) is a dominating set whose size is the domination number of $G$, that is, the smallest size of a dominating set of $G$. Over the family of all MDSs of $G$, a node $v$ is

- *critical* if $v$ belongs to every MDS,
- *redundant* if $v$ belongs to no MDS.

**Proposition.** If a node $v$ has at least one neighbour and every neighbour of $v$ is critical, then $v$ is redundant.

## Depends on

- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md)
- [Domination number](../../../../GraphTheory/independence-and-domination/dominating-sets/domination-number.md)

## Proof depends on

- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md)
- [Domination number](../../../../GraphTheory/independence-and-domination/dominating-sets/domination-number.md)

## Expansion

Suppose an MDS $M$ contains $v$. All neighbours of $v$ are critical, hence in $M$. Removing $v$ keeps domination: $v$ is dominated by any of its neighbours, and every other node that $v$ dominated is a neighbour of $v$ and therefore lies in $M$. So $M \setminus \{v\}$ is a smaller dominating set, a contradiction. (The hypothesis that $v$ has a neighbour is needed: an isolated node is in every dominating set.)

## Sources

- M. Ishitsuka, T. Akutsu, J. C. Nacher, "Critical controllability in proteome-wide protein interaction network integrating transcriptome", Scientific Reports 6 (2016) 23541, Methods: Proposition 1 (redundant proposition), <https://doi.org/10.1038/srep23541>, PMCID PMC4819195.
