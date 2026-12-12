# Multispecies coalescent

## Species trees

- [Rooted binary species tree with branch lengths](species-tree.md)
- [Species tree with nonnegative branch lengths](nonneg-lengths.md)
- [Species below a node of a species tree](taxa.md)
- [Clusters of a species tree](clusters.md)
- [Topology of a species tree](shape.md)

## Tavaré's probabilities sum to one

- [Tavaré's probabilities sum to one](sum-tavare-prob.md)
- [Tavaré's probabilities are nonnegative](tavare-prob-nonneg.md)

## Coalescence inside one population

- [Lineages after the first coalescence events of a ranked history](merge-along.md)
- [Merging lineages from singletons gives the ancestral blocks](merge-along-singletons.md)
- [Clusters formed along a ranked history](clades-along.md)

## The multispecies coalescent

- [Coalescence along one branch of the species tree](branch-step.md)
- [Law of the lineages leaving a species-tree branch](exit-law.md)
- [The multispecies coalescent](gene-tree-prob.md)
- [Root branch length does not affect gene-tree probabilities](gene-tree-prob-node-length.md)
- [Exit law of a constant continuation](exit-law-eq-const.md)
- [Normalization of gene-tree probabilities](gene-tree-prob-true.md)
- [Total gene-tree probability is one](gene-tree-prob-eq-one.md)
- [Nonnegativity of the exit law](exit-law-nonneg.md)
- [Gene-tree probabilities are nonnegative](gene-tree-prob-nonneg.md)

## Evaluating random-joining expectations

- [Expectation under random joining as an average over histories](integral-random-joining.md)
- [Rational-valued expectation under random joining](integral-random-joining-rat-cast.md)
- [Random-joining probability as a fraction of ranked histories](random-joining-real.md)
- [Additivity of the exit law](exit-law-add.md)
- [Additivity of gene-tree probabilities](gene-tree-prob-or.md)
- [Gene-tree probabilities are at most one](gene-tree-prob-le-one.md)

## Tavaré's formula for two and three lineages

- [Two lineages remain distinct with probability $e^{-t}$](tavare-prob-two-two.md)
- [Two lineages coalesce with probability $1 - e^{-t}$](tavare-prob-two-one.md)
- [Three lineages remain distinct with probability $e^{-3t}$](tavare-prob-three-three.md)
- [Three lineages have two ancestors at time $t$](tavare-prob-three-two.md)
- [Three lineages have one ancestor at time $t$](tavare-prob-three-one.md)

## Three species

- [Three-species tree ((0, 1), 2)](triple.md)
- [Three-gene tree with a given cherry](triple-tree.md)
- [Clusters of the three-species tree](clusters-triple.md)
- [Three-species concordance](gene-tree-prob-triple-matching.md)
- [Probability of the discordant three-species gene tree with cherry $\{0, 2\}$](gene-tree-prob-triple-cherry-02.md)
- [Probability of the discordant three-species gene tree with cherry $\{1, 2\}$](gene-tree-prob-triple-cherry-12.md)
- [No anomalous gene trees for three species](triple-no-anomaly.md)
- [Wright–Fisher limit of the no-coalescence probability](tendsto-no-coal-prob-pow-floor-two.md)

## Four species: the anomaly zone

- [Caterpillar four-species tree](caterpillar.md)
- [Balanced four-species tree](balanced.md)
- [Caterpillar four-gene tree](caterpillar-tree.md)
- [Balanced four-gene tree](balanced-tree.md)
- [Clusters of the caterpillar species tree](clusters-caterpillar.md)
- [Degnan–Rosenberg probability of the matching caterpillar gene tree](dr-f.md)
- [Degnan–Rosenberg formula g for the gene tree ((A, C), (B, D))](dr-g.md)
- [Degnan–Rosenberg formula h for the gene tree ((A, B), (C, D))](dr-h.md)
- [The matching gene tree](gene-tree-prob-caterpillar-matching.md)
- [Probability of the gene tree ((A, C), (B, D)) on the caterpillar](gene-tree-prob-caterpillar-ac-bd.md)
- [Probability of the gene tree ((A, D), (B, C)) on the caterpillar](gene-tree-prob-caterpillar-ad-bc.md)
- [Probability of the gene tree ((A, B), (C, D)) on the caterpillar](gene-tree-prob-caterpillar-ab-cd.md)
- [Boundary of the four-species anomaly zone](anomaly-a.md)
- [Boundary for three anomalous gene trees](anomaly-b.md)
- [$g(x, y) < h(x, y)$ for a positive shallower branch](dr-g-lt-dr-h.md)
- [The boundary $a(x)$ of the anomaly zone](dr-f-lt-dr-h-iff.md)
- [Degnan–Rosenberg criterion: $f(x, y) < g(x, y)$ iff $y < b(x)$](dr-f-lt-dr-g-iff.md)
- [Value $\log(7/6)$ of the three-anomaly boundary at zero](anomaly-b-zero.md)
- [Three-anomaly boundary is maximal at zero](anomaly-b-le-anomaly-b-zero.md)
- [Anomaly-zone boundary blows up for short deep branches](tendsto-anomaly-a.md)
- [Anomalous gene tree on four species](caterpillar-anomalous-iff.md)
- [Anomaly of ((A, C), (B, D)) and ((A, D), (B, C)) on the caterpillar](caterpillar-anomalous-ac-bd-iff.md)
- [Balanced gene tree on four genes](is-balanced-gene-tree.md)
- [Only balanced gene trees can be anomalous on the caterpillar](caterpillar-le-matching.md)
- [$g(x, y) \le h(x, y)$ for a nonnegative shallower branch](dr-g-le-dr-h.md)
- [The four-species anomaly zone](caterpillar-exists-anomalous-iff.md)
- [No anomalous gene trees on the balanced four-species tree](balanced-no-anomaly.md)

## Five or more species: anomaly zones

- [The five-taxon caterpillar species tree has an anomaly zone](five-taxon-anomaly-zone-for-the-caterpillar-shap.md)
- [The five-taxon pseudocaterpillar species tree has an anomaly zone](five-taxon-anomaly-zone-for-the-pseudocaterpilla.md)
- [The five-taxon balanced species tree has an anomaly zone](five-taxon-anomaly-zone-for-the-balanced-shape.md)
- [An anomalous root subtree makes the whole species tree anomalous](extension-lemma-anomaly-persists-when-adding-a-t.md)
- [Maximally probable labelled topology under the Yule model](n-maximally-probable-labelled-topology.md)
- [A species tree that is not maximally probable has an anomaly zone](non-maximally-probable-species-trees-have-an-anomaly-zone.md)
- [Maximally probable species trees on five to eight species have an anomaly zone](maximally-probable-small-species-trees-have-an-anomaly-zone.md)
- [Every species tree with at least five species has an anomaly zone](every-species-tree-with-five-species-has-an-anomaly-zone.md)

## Unrooted quartets

- [Gene tree displaying a quartet split](displays-split.md)
- [No anomalous unrooted quartets, caterpillar species tree](gene-tree-prob-caterpillar-split-01.md)
- [Probability of quartet split 02|13 on the caterpillar tree](gene-tree-prob-caterpillar-split-02.md)
- [Probability of quartet split 03|12 on the caterpillar tree](gene-tree-prob-caterpillar-split-03.md)
- [No anomalous unrooted quartets, balanced species tree](gene-tree-prob-balanced-split-01.md)
- [Probability of quartet split 02|13 on the balanced tree](gene-tree-prob-balanced-split-02.md)
- [Probability of quartet split 03|12 on the balanced tree](gene-tree-prob-balanced-split-03.md)
- [The species quartet maximizes quartet support](split-01-most-probable.md)

## Clade probabilities under random joining

- [Clade of a ranked history](is-clade.md)
- [Clade probability](random-joining-is-clade.md)
- [Clade probability under random joining for at most five genes](random-joining-is-clade-of-le-five.md)

- [The multispecies coalescent as a constructed process](msc-realization-gene-tree-probability-equals-the.md)
- [Network multispecies coalescent on a fixed network](fixed-network-coalescent/README.md)
- [One species-tree branch: exit law and merge order of the realized coalescent](one-species-tree-branch-exit-law-and-merge-order.md)
- [Branch counts and merger orders](branch-counts-and-merger-orders/README.md)
- [Gene tree density under the multispecies coalescent with branch population functions](gene-tree-density-under-the-multispecies-coalescent-with-branch-population-functions.md)
- [Hierarchical Bayesian posterior for species trees from multilocus data](hierarchical-bayesian-posterior-for-species-trees-from-multilocus-data.md)
- [Hard and soft anomalous networks under the network multispecies coalescent](anomalous-networks-under-correlated-inheritance.md)
- [Concordance-factor signatures of cycles in level-1 quartet networks](big-cycle-property-detects-4-cycles.md)

## Network identifiability under the multispecies coalescent

Which features of the network topology and which inheritance probabilities can be recovered?
The questions below fix the network class, the sampling scheme and the data: either the distribution
of rooted gene-tree topologies or the probabilities of unrooted quartet splits.

For background on modelling hybridization together with incomplete lineage sorting, see C. Meng and
L. S. Kubatko, [*Detecting hybrid speciation in the presence of incomplete lineage sorting using gene tree incongruence: a model*](https://europepmc.org/article/MED/19038278),
*Theoretical Population Biology* 75 (2009), 35–45, abstract.

- [A second allele distinguishes two networks with the same displayed trees](gene-tree-distinguishability-with-a-second-allele.md)
- [Quartet concordance factors for a five-taxon tree and its central triangles](five-taxon-triangle-concordance-factors.md)
- [Detecting a five-taxon triangle and testing its hybrid location](five-taxon-triangle-sign-test.md)
- [Recovering an inheritance probability on a five-taxon triangle with one known stem](five-taxon-triangle-inheritance-probability.md)
- [Identifiability of level-1 networks from orderings of quartet concordance factors](level-1-network-identifiability-from-quartet-concordance-factor-orderings.md)
- [Numerical parameter identifiability on a level-1 network from quartet CFs](level-1-numerical-parameter-identifiability.md)
- [Topological identifiability of a level-1 species network from quartet CFs](level-1-topological-identifiability-from-quartet-cfs.md)
- [Two-cycles of a level-1 network are not identifiable from quartet CFs](level-1-two-cycles-not-identifiable.md)
- [Quartet concordance factors do not depend on the root of a network](quartet-cfs-independent-of-the-root.md)
- [Quartet concordance factors depend only on the unrooted quartet network](quartet-concordance-factors-depend-only-on-the-unrooted-quartet-network.md)
- [Three-cycles with a two-leaf hybrid are the source of four-taxon anomalies](three-two-cycles-and-four-taxon-anomalies.md)
- [A degree-2 sub-blob can be replaced by a single edge without changing quartet CFs](two-sub-blob-replacement-preserves-quartet-cfs.md)
## Networks: the tree of blobs
- [Tree of blobs of a species network under the coalescent](tree-of-blobs-identifiability/README.md)
- [Species tree estimation under taxon deletion](species-tree-estimation-under-taxon-deletion/README.md)
- [Depth and anomaly definitions for species trees](depth-and-anomaly-definitions/README.md)
- [Depth characterization of anomaly-producing species trees](depth-characterization-of-anomaly-producing-species-trees.md)
- [Anomalous gene trees in phylogenetic networks](anomalous-gene-trees-in-phylogenetic-networks/README.md)
- [Ranked gene tree probabilities](ranked-gene-tree-probabilities/README.md)
- [Three-species species-tree estimation](three-species-species-tree-estimation/README.md)
- [Time-dependent migration in the multispecies coalescent](time-dependent-migration-in-the-multispecies-coalescent/README.md)
- [Ancestral configurations of gene trees](ancestral-configurations-of-gene-trees/README.md)
- [Lattices of ancestral configurations](lattices-of-ancestral-configurations/README.md)
- [TRAILS coalescent hidden Markov model on a three-species tree](trails-coalescent-hidden-markov-model-on-a-three-species-tree.md)
- [Enumeration of coalescent histories](enumeration-of-coalescent-histories/README.md)
- [Label-switching unidentifiability of bidirectional introgression](label-switching-unidentifiability-of-bidirectional-introgression.md)
- [Gene-tree density under the multispecies coalescent with introgression](multispecies-coalescent-with-introgression-gene-tree-density.md)
- [Compact coalescent histories](compact-coalescent-histories/README.md)
- [Nested fragmentation processes](nested-fragmentation-processes/README.md)
- [Nested Kingman coalescent](nested-kingman-coalescent/README.md)
- [Coalescent histories of lodgepole species trees](coalescent-histories-of-lodgepole-species-trees/README.md)
- [Species-tree inference](species-tree-inference/README.md)

## Matching coalescent histories

- [Matching Coalescent History](matching-coalescent-history.md)
- [Num Matching Histories](num-matching-histories.md)
- [The branch of an internal node](branch.md)
- [A matching coalescent history from its branches](of-prefix.md)
- [Matching coalescent histories in prefix form](prefix-equiv.md)

## First events of the time-inhomogeneous structured coalescent

- [Measurable event Rate](measurable-event-rate.md)
- [Event Rate nonneg](event-rate-nonneg.md)
- [Card channel](card-channel.md)
- [Backward Rate proportional split](backward-rate-proportional-split.md)
- [Backward Rate affine](backward-rate-affine.md)
- [Backward Rate const size](backward-rate-const-size.md)
- [Epoch Law counts](epoch-law-counts.md)
- [Channel wait cdf](channel-wait-cdf.md)
- [Integral backward Rate affine](integral-backward-rate-affine.md)
- [Integral backward Rate const size](integral-backward-rate-const-size.md)
- [Backward Rate balance](backward-rate-balance.md)
- [Backward Rate split sum](backward-rate-split-sum.md)
- [Epoch Law zero eq race](epoch-law-zero-eq-race.md)
- [Event Rate rescale](event-rate-rescale.md)
- [Pair coalescence law](pair-coalescence-law.md)
- [Lineage migration law](lineage-migration-law.md)

## Species tree estimation under taxon deletion

- [Positive Lengths](positive-lengths.md)
- [Admissible](admissible.md)
- [Unrooted Topology](unrooted-topology.md)
- [Restrict Clusters](restrict-clusters.md)
- [Add Root Length](add-root-length.md)
- [Restrict Tree](restrict-tree.md)
- [Deletion](deletion.md)
- [Obs Prob](obs-prob.md)
- [Full Data Prob](full-data-prob.md)
- [Estimate Prob](estimate-prob.md)
- [Is Consistent](is-consistent.md)
- [Topology-dependent taxon deletion destroys identifiability](exists-deletion-not-is-consistent.md)

## Independent taxon deletion commutes with the multispecies coalescent

- [Independent taxon deletion commutes with the multispecies coalescent](gene-tree-prob-restrict-clusters.md)

## Compact coalescent histories: regrouping the sum over coalescent histories

- [Subtree Of](subtree-of.md)
- [Branch Length](branch-length.md)
- [History](history.md)
- [Gene Tree](gene-tree.md)
- [Loc](loc.md)
- [Histories](histories.md)
- [Sample Count](sample-count.md)
- [Upper Count](upper-count.md)
- [Lower Count](lower-count.md)
- [Coal Count](coal-count.md)
- [Inv Coal Prod](inv-coal-prod.md)
- [Merge Weight](merge-weight.md)
- [Num Merge Seqs](num-merge-seqs.md)
- [Branch Prob](branch-prob.md)
- [History Term](history-term.md)
- [Compact](compact.md)
- [Compact Histories](compact-histories.md)
- [Upper Of](upper-of.md)
- [Lower Of](lower-of.md)
- [Coal Of](coal-of.md)
- [Coalescent Coeff](coalescent-coeff.md)
- [Coal Counts](coal-counts.md)
- [Restricted Coeff](restricted-coeff.md)
- [Regrouping the coalescent-history sum by compact histories](sum-histories-eq-sum-compact-histories.md)

## Site patterns of three species under the multispecies coalescent

- [Rooted Triple](rooted-triple.md)
- [Site Pattern](site-pattern.md)
- [Cherry Pattern](cherry-pattern.md)
- [Site Pattern](site-pattern-2.md)
- [Cherry Site Prob](cherry-site-prob.md)
- [Site Prob](site-prob.md)
- [Pattern Prob](pattern-prob.md)
- [Params](params.md)
- [Cherry Region](cherry-region.md)
- [Root Region](root-region.md)
- [Cherry Density](cherry-density.md)
- [Root Density](root-density.md)
- [The multispecies-coalescent density](msc-density.md)
- [The marginal site-pattern probabilities](marginal-pattern-prob.md)
- [The independent-sites likelihood](isml-likelihood.md)
- [Is Isml Estimate](is-isml-estimate.md)
- [The Jukes–Cantor site-pattern probabilities on a gene tree](pattern-prob-eq.md)
- [Sum pattern Prob eq one](sum-pattern-prob-eq-one.md)
- [Cherry](cherry.md)
- [The gene-tree probabilities of the density](integral-msc-density.md)
- [The density agrees with the multispecies coalescent](integral-msc-density-eq-gene-tree-prob.md)
- [The marginal site-pattern probabilities form a probability distribution](sum-marginal-pattern-prob.md)
- [Marginal Pattern Prob pos](marginal-pattern-prob-pos.md)
- [The cherry pattern is the most probable](marginal-pattern-prob-lt.md)
- [The two other patterns are equally probable](marginal-pattern-prob-eq-of-ne.md)
- [Isml prefers the tree of the majority pattern at every parameter value](isml-likelihood-lt.md)
- [Isml infers the tree of the majority pattern](eq.md)
- [Cherry-pattern probabilities and the independent-sites likelihood of three-species trees](isml-selects-majority-site-pattern.md)
