# A species tree that is not maximally probable has an anomaly zone

**Lemma (Degnan and Rosenberg).** For every $n \ge 4$, a species-tree topology on $n$ taxa, [each taxon labelling exactly one leaf](depth-and-anomaly-definitions/well-formed.md), that is not [$n$-maximally probable](n-maximally-probable-labelled-topology.md) [produces anomalies](depth-and-anomaly-definitions/produces-anomalies.md): there are [admissible branch lengths](depth-and-anomaly-definitions/admissible-lengths.md), positive and finite on every internal branch below the root, for which, under the [multispecies coalescent](gene-tree-prob.md), some gene-tree topology is strictly more probable than the one matching the species tree.

The branch lengths are taken positive and short. Let $E$ be the event that no two gene lineages coalesce below the root of the species tree. Conditional on $E$ all lineages enter the root population, and the gene-tree topology has the Yule law. As the internal lengths tend to zero the probability of $E$ tends to one, so the unconditional law converges to the Yule law and the strict gap persists. In detail, let $p$ be the Yule probability of a labelled topology, $\psi$ the topology of the species tree and $L$ one maximally probable labelled topology, so that $p(L) > p(\psi)$ by hypothesis. If $E$ has probability $1 - \varepsilon$, then the gene tree has topology $L$ with probability at least $(1 - \varepsilon)\,p(L)$ and topology $\psi$ with probability at most $(1 - \varepsilon)\,p(\psi) + \varepsilon$, which is smaller for small $\varepsilon$. At positive lengths the unconditional law itself need not be the Yule law: for $(((A, B), C), D)$ the matching topology has probability $1/18$ given $E$ and at least $1/9$ given that $E$ fails. The five-taxon [caterpillar](five-taxon-anomaly-zone-for-the-caterpillar-shap.md) and [pseudocaterpillar](five-taxon-anomaly-zone-for-the-pseudocaterpilla.md) shapes are the worked instances of this case.

So among species trees on at least four taxa, only the maximally probable topologies can escape having an anomaly zone, and for $n \in \{5, 6, 7, 8\}$ [they do not escape either](maximally-probable-small-species-trees-have-an-anomaly-zone.md).

## Depends on

- [Maximally probable labelled topology under the Yule model](n-maximally-probable-labelled-topology.md)
- [The multispecies coalescent](gene-tree-prob.md)
- [Species labelling exactly one leaf each](depth-and-anomaly-definitions/well-formed.md)
- [Admissible branch lengths](depth-and-anomaly-definitions/admissible-lengths.md)
- [Species-tree topologies that produce anomalies](depth-and-anomaly-definitions/produces-anomalies.md)

## Proof depends on

- [The five-taxon caterpillar species tree has an anomaly zone](five-taxon-anomaly-zone-for-the-caterpillar-shap.md)
- [The five-taxon pseudocaterpillar species tree has an anomaly zone](five-taxon-anomaly-zone-for-the-pseudocaterpilla.md)

## Sources

- J. H. Degnan and N. A. Rosenberg, "Discordance of species trees with their most likely gene trees", *PLoS Genetics* 2 (2006), e68, <https://doi.org/10.1371/journal.pgen.0020068>, Lemma 4 and the overview of its proof.
