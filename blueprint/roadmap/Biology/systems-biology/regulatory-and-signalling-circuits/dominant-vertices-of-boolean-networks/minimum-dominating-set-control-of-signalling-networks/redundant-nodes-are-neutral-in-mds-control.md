# Redundant nodes are neutral in MDS control

This page compares two ways to classify the nodes of a network in the minimum dominating set (MDS) model of control. The first way asks whether a node belongs to the minimum dominating sets. The second way asks how deleting the node changes the size of a minimum dominating set. The question is what a node that lies in no minimum dominating set does to that size.

Let $G = (V, E)$ be a finite undirected graph, or a directed graph with domination along edge directions. A node $u$ dominates a node $v$ if $u$ and $v$ are joined by an edge, and in a directed graph if $(u, v) \in E$. A set $S \subseteq V$ is a dominating set if every node of $V$ is in $S$ or is dominated by some node of $S$. A minimum dominating set (MDS) is a dominating set with the minimum number of nodes, and $N_D(G)$ is the size of an MDS of $G$. For a node $v$, $G - v$ is the graph obtained by deleting $v$ with its incident edges. Classify a node $v$

- by its membership in MDSs: **redundant** if $v$ lies in no MDS of $G$;
- by the effect of deleting it: **indispensable** if $N_D(G - v) > N_D(G)$, **dispensable** if $N_D(G - v) < N_D(G)$, **neutral** if $N_D(G - v) = N_D(G)$.

**Proposition.** Every redundant node is neutral.

## Expansion

Let $v$ be redundant. Then every MDS $U$ of $G$ avoids $v$. Every node of $G - v$ outside $U$ was dominated by a node of $U$, which is not $v$, so $U$ still dominates $G - v$ and $N_D(G - v) \le N_D(G)$. Thus $v$ is not indispensable. If $v$ were dispensable, an MDS $U$ of $G - v$ with $|U| = N_D(G) - 1$ would give the dominating set $U \cup \{v\}$ of $G$ of size $N_D(G)$, an MDS containing $v$, contradicting redundancy. This relation distinguishes the MDS model from maximum-matching controllability, where the corresponding classes do not nest this way. In the human signalling network studied in the source all redundant nodes were indeed neutral.

## Depends on

- [One-step controllability of a nonlinear network from a minimum dominating set](one-step-controllability-from-a-minimum-dominating-set.md)
- [Domination number](../../../../../GraphTheory/independence-and-domination/dominating-sets/domination-number.md)

## Proof depends on

None.

## Sources

- V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco, V. Sunitha, G. Bagler, J.-M. Schwartz and D. L. Robertson, *Network controllability analysis of intracellular signalling reveals viruses are actively controlling molecular systems*, Scientific Reports 9 (2019), 2066. DOI: <https://doi.org/10.1038/s41598-018-38224-9>. PMCID: PMC6375943. Methods, section “Classification of nodes based on their impact to size of driver nodes set in MDS”, Proposition 2.
