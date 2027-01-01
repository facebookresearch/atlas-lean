# Every species tree with at least five species has an anomaly zone

Every rooted binary species-tree topology on $n \ge 5$ species, [each species labelling exactly one leaf](depth-and-anomaly-definitions/well-formed.md) and one lineage sampled per species, [produces anomalies](depth-and-anomaly-definitions/produces-anomalies.md):
it has [admissible lengths](depth-and-anomaly-definitions/admissible-lengths.md), positive and finite on every internal branch below the root, for which, under the [multispecies coalescent](gene-tree-prob.md),
some gene-tree topology is strictly more probable than the one matching the species tree. With such lengths a tree on three species [has no anomalous gene trees](triple-no-anomaly.md), and of the trees on
four species the caterpillar has an [anomaly zone](caterpillar-exists-anomalous-iff.md) while the balanced tree [has none](balanced-no-anomaly.md).

## Depends on

- [The multispecies coalescent](gene-tree-prob.md)
- [Species labelling exactly one leaf each](depth-and-anomaly-definitions/well-formed.md)
- [Admissible branch lengths](depth-and-anomaly-definitions/admissible-lengths.md)
- [Species-tree topologies that produce anomalies](depth-and-anomaly-definitions/produces-anomalies.md)
- [Maximally probable labelled topology under the Yule model](n-maximally-probable-labelled-topology.md)

## Proof depends on

- [A species tree that is not maximally probable has an anomaly zone](non-maximally-probable-species-trees-have-an-anomaly-zone.md)
- [Maximally probable species trees on five to eight species have an anomaly zone](maximally-probable-small-species-trees-have-an-anomaly-zone.md)
- [An anomalous root subtree makes the whole species tree anomalous](extension-lemma-anomaly-persists-when-adding-a-t.md)

## Proof outline

Strong induction on the number of taxa. A topology that is not [$n$-maximally probable](n-maximally-probable-labelled-topology.md) is handled directly, for every $n \ge 4$, by making the internal branches short. A topology that is $n$-maximally probable is handled by cases for $n \in \{5, 6, 7, 8\}$, which gives the base.

For the step, let $N \ge 8$ and suppose every species tree on $n$ taxa with $5 \le n \le N$ produces anomalies, and let $\psi$ be an $(N+1)$-maximally probable topology. Of the two subtrees immediately descended from the root, one has a number of taxa in $\{5, 6, \ldots, N\}$, so by the inductive hypothesis its labelled topology produces anomalies. Branch lengths for the whole tree can then be chosen so that the lineages in that subtree are likely to give rise to an anomalous gene tree while those in the other subtree are likely not to, and [an anomalous root subtree makes the whole tree anomalous](extension-lemma-anomaly-persists-when-adding-a-t.md).

The source does not reproduce the $n = 6, 7, 8$ cases or the general Yule computation behind the short-branch argument as separate results; they are carried inside the two lemmas above.

## Sources

- J. H. Degnan and N. A. Rosenberg, "Discordance of species trees with their most likely gene trees", PLoS Genetics 2 (2006), e68, <https://doi.org/10.1371/journal.pgen.0020068>, Proposition 2 and its proof, with Definition 3 and Lemmas 4 and 5.
