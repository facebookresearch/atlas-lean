# Data with no segregating sites do not identify the topology of three genes

For a sample of $n = 3$ genes under Kingman's coalescent with infinitely-many-sites mutation at rate $\theta/2$ per lineage, the probability
of observing no segregating site given the genealogy $G$ is $e^{-(\theta/2) L(G)}$, where $L$ is the [total branch length](../../kingman-s-coalescent-and-watterson-s-estimator/total-length.md), because the number of mutations
is [conditionally Poisson](has-cond-distrib-seg-sites-of-mutation.md) with mean $(\theta/2) L(G)$. The two genealogies $((1,2),3)$ and $((1,3),2)$ with the same coalescence heights
$t_a < t_{\mathrm{root}}$ have the same total length $t_a + 2t_{\mathrm{root}}$, and under [the law of the Kingman genealogy](../pairwise-differences-under-poisson-mutation/kingman-genealogy-measure.md) the ranked topology follows random joining, which for three genes is uniform over
the three labeled topologies, and is independent of the coalescence times. Hence, by [Bayes' rule](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/bayes-rule/posterior-eq-bayes-posterior.md), given zero segregating sites the posterior on the topology is
uniform, $\frac13$ each, and every estimator of the topology is correct with posterior probability exactly $\frac13$. Data with segregating
sites can break the symmetry: singletons in unequal numbers per leaf give unequal likelihoods.

The [marked Kingman model](../pairwise-differences-under-poisson-mutation/kingman-tree-mutation-measure.md)
with $\theta\ge 0$ gives the joint law of the genealogy $G=((T_2,T_3),H)$ and the branch
mutation counts. The [ranked labeled history](../../ranked-labeled-histories-of-coalescent-trees/ranked-history.md)
$H$ specifies which pair of genes merges first. The time with $k$ lineages is $T_k$;
the merger heights are $t_a=T_3$ and $t_{\mathrm{root}}=T_3+T_2$.

The data form a multiset with one entry per [segregating site](seg-sites.md): the
[set of genes below the branch](../pairwise-differences-under-poisson-mutation/branch-block.md)
that carries the mutation. An estimator chooses one of the three topologies from these
data alone, possibly using randomness independent of the marked genealogy.

For the singleton comparison, take $\theta>0$, fix $0<t_a<t_{\mathrm{root}}$ and suppose
each site in the data has just one carrier. If genes $i$ and $j$ carry different numbers
of singletons, the data have different likelihoods under the topology leaving $i$ out of
the first pair and the one leaving $j$ out.

## Depends on

- [Marked Kingman model with random-joining topology](../pairwise-differences-under-poisson-mutation/kingman-tree-mutation-measure.md)
- [Ranked labeled history](../../ranked-labeled-histories-of-coalescent-trees/ranked-history.md)
- [Sampled genes below a branch of the genealogy](../pairwise-differences-under-poisson-mutation/branch-block.md)
- [Number of segregating sites under infinite-sites mutation](seg-sites.md)
- [Total branch length of a coalescent genealogy](../../kingman-s-coalescent-and-watterson-s-estimator/total-length.md)
- [Law of the Kingman genealogy with random-joining topology](../pairwise-differences-under-poisson-mutation/kingman-genealogy-measure.md)

## Proof depends on

- [Genealogy marginal of the marked model](../pairwise-differences-under-poisson-mutation/measure-preserving-genealogy.md)
- [Probability of each ranked labeled history under random joining](../../ranked-labeled-histories-of-coalescent-trees/random-joining-singleton.md)
- [Conditional law of the counts given the genealogy in the marked model](../pairwise-differences-under-poisson-mutation/has-cond-distrib-kingman-tree-mutation-m.md)
- [The mutation kernel at a genealogy is a product of Poisson laws](../pairwise-differences-under-poisson-mutation/kingman-tree-mutation-kernel-apply.md)
- [The number of segregating sites is conditionally Poisson given the epoch lengths](has-cond-distrib-seg-sites-of-mutation.md)
- [Branch lengths sum almost surely to the total branch length](sum-kingman-branch-length-epochs.md)
- [Probability of no segregating sites](../infinite-sites-sampling-formula/measure-real-seg-sites-eq-zero-of-mutati.md)
- [Bayes' rule for discrete observations](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/bayes-rule/posterior-eq-bayes-posterior.md)

## Sources

- J. F. C. Kingman, "The coalescent", Stochastic Processes and their Applications 13 (1982), 235–248, <https://doi.org/10.1016/0304-4149(82)90011-4> (exchangeability of the ranked topology). The statement is derived above.
