# Maximally probable species trees on five to eight species have an anomaly zone

**Lemma (Degnan and Rosenberg).** For every $n \in \{5, 6, 7, 8\}$, a species-tree topology on $n$ taxa, [each taxon labelling exactly one leaf](depth-and-anomaly-definitions/well-formed.md), that is [$n$-maximally probable](n-maximally-probable-labelled-topology.md) [produces anomalies](depth-and-anomaly-definitions/produces-anomalies.md): there are [admissible branch lengths](depth-and-anomaly-definitions/admissible-lengths.md), positive and finite on every internal branch below the root, for which some gene-tree topology is strictly more probable under the [multispecies coalescent](gene-tree-prob.md) than the one matching the species tree.

The proof is by cases: the $n$-maximally probable labelled topologies are determined for each of $n = 5, 6, 7, 8$, and each is shown to produce an anomaly by an explicit choice of short and long branch lengths. For $n = 5$ the maximally probable shape is the [balanced tree](five-taxon-anomaly-zone-for-the-balanced-shape.md) $(((A, B), C), (D, E))$, whose anomaly zone is given its own page; its anomalous gene tree is $((A, B), (C, (D, E)))$. For $n = 6, 7, 8$ the maximally probable topologies are $(((A, B), (C, D)), Z)$ with $Z = (E, F)$, $(E, (F, G))$ and $((E, F), (G, H))$, up to the names of the taxa. With the branches from the root down to the pairs $(A, B)$ and $(C, D)$ short enough, and the branch above $Z$ and those inside it long enough, $(((A, B), C), (D, Z))$ is an anomalous gene tree, for instance $(((A, B), C), (D, (E, F)))$ for $n = 6$ (the source's Figure 3b–d).

Together with the case of a [topology that is not maximally probable](non-maximally-probable-species-trees-have-an-anomaly-zone.md), this settles every species tree on five to eight taxa, and it is the base of the induction that settles the rest.

## Depends on

- [Maximally probable labelled topology under the Yule model](n-maximally-probable-labelled-topology.md)
- [The multispecies coalescent](gene-tree-prob.md)
- [Species labelling exactly one leaf each](depth-and-anomaly-definitions/well-formed.md)
- [Admissible branch lengths](depth-and-anomaly-definitions/admissible-lengths.md)
- [Species-tree topologies that produce anomalies](depth-and-anomaly-definitions/produces-anomalies.md)

## Proof depends on

- [The five-taxon balanced species tree has an anomaly zone](five-taxon-anomaly-zone-for-the-balanced-shape.md)

## Sources

- J. H. Degnan and N. A. Rosenberg, "Discordance of species trees with their most likely gene trees", *PLoS Genetics* 2 (2006), e68, <https://doi.org/10.1371/journal.pgen.0020068>, Lemma 5, its proof overview, and Figure 3.
