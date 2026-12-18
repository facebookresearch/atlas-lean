# Bayesian networks

- [Splitting a sum over $\alpha^{n+1}$ at the last coordinate](sum-snoc.md)
- [Chain of conditional distributions](chain.md)
- [Joint distribution of a chain](joint.md)
- [Marginalizing the last variable of a chain](sum-joint-snoc.md)
- [The joint distribution of a chain sums to one](sum-joint.md)
- [Conditionals of the joint of a chain](cond-eq-div.md)
- [Factorization of the joint of a chain](joint-eq-prod.md)
- [Joint distribution determined by the first conditionals](joint-congr.md)
- [Replacing one conditional of a chain](update.md)
- [The chain rule](exists-chain.md)
- [Bayesian network](bayes-net.md)
- [The chain of a Bayesian network](to-chain.md)
- [Joint distribution of a Bayesian network](joint-2.md)
- [Factorization of a Bayesian network](joint-eq-prod-2.md)
- [The joint distribution of a Bayesian network sums to one](sum-joint-2.md)
- [The ordered Markov property](cond-eq-cpt.md)
- [Marginal on a finite set of nodes as a filtered sum](marginal-coe.md)
- [Conditional independence for finite sets of nodes](cond-indep-coe-iff.md)
- [A marginal depends only on the fixed variables](marginal-congr-of-eq-on.md)
- [Fixing more variables decreases the marginal](marginal-le-of-subset.md)
- [Summing out one more variable from a marginal](marginal-eq-sum-insert.md)
- [Symmetry of conditional independence](cond-indep-symm.md)
- [Decomposition](cond-indep-mono-left.md)
- [Weak union](cond-indep-weak-union.md)
- [Ancestral set of nodes](is-ancestral.md)
- [Product of the tables of an ancestral set](anc-prod.md)
- [The ancestral product on all nodes is the joint](anc-prod-univ.md)
- [The law of an ancestral set depends only on its tables](marginal-joint-eq-anc-prod.md)
- [Global Markov property for finite sets of nodes](cond-indep-of-d-separated-finset.md)
- [The global Markov property](cond-indep-of-d-separated.md)
- [Descendants come later in the topological order](le.md)
- [The local directed Markov property](cond-indep-local.md)
- [Completeness of d-separation](exists-not-cond-indep-of-not-d-separated.md)
- [Parents as nodes](parent-set.md)
- [Membership in the parent set](mem-parent-set.md)
- [Parents come first](lt-of-mem-parent-set.md)
- [Non-parent predecessors](non-parent-pred.md)
- [Ordered Markov property of a law](ordered-markov.md)
- [Factorizing laws have the ordered Markov property](ordered-markov-joint.md)
- [Extension of parent values](extend-pa.md)
- [The extension has the prescribed parent values](extend-pa-apply-cast-le.md)
- [The conditional law of a node given its parents](cond-table.md)
- [Value of the conditional table of a law](cond-table-weights.md)
- [The network of conditional tables of a law](cond-net.md)
- [Markov laws factorize](exists-bayes-net-of-ordered-markov.md)
- [The ordered Markov property is equivalent to factorization](ordered-markov-iff-exists-bayes-net.md)
- [The global Markov property for a graph](global-markov-for.md)
- [The local Markov property for a graph](local-markov-for.md)
- [Parents separate a node from its other non-descendants](d-separated-local.md)
- [Factorization implies the global Markov property](global-markov-for-of-factorizes.md)
- [The global Markov property implies the local one](local-markov-for-of-global-markov-for.md)
- [The local Markov property implies the ordered one](ordered-markov-of-local-markov-for.md)
- [The directed Markov properties are equivalent](directed-markov-tfae.md)

## Related topics

- [Conditional independence on finite configuration spaces](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/README.md):
  the notion of conditional independence used by the global Markov property.
- [Gaussian graphical models](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/README.md):
  the undirected, Gaussian counterpart, where conditional independence is read off the zeros of
  the precision matrix.
- [Causal Bayesian networks](../causal-bayesian-networks/README.md): the same networks read
  causally, with interventions.

- [Conditional independence given the Markov blanket](cond-indep-markov-blanket.md)

- [The Markov blanket d-separates a node from all other nodes](d-separated-markov-blanket.md)

- [Markov Blanket](markov-blanket.md)

- [A network with a node has a nonempty value type](nonempty-of-succ.md)

- [The product of the tables is a law, for every finite value type](sum-prod-cpt.md)

- [The directed Markov properties are equivalent, for every finite value type](directed-markov-tfae-prod.md)

- [Markov laws factorize, for every finite value type](exists-bayes-net-prod-of-ordered-markov.md)

- [The ordered Markov property implies the local one, for every finite value type](local-markov-for-of-ordered-markov.md)

- [Factorization implies the local Markov property, for every finite value type](local-markov-for-prod-cpt.md)

- [The ordered Markov property is equivalent to factorization, for every finite value type](ordered-markov-iff-exists-bayes-net-prod.md)

- [Factorization implies the ordered Markov property, for every finite value type](ordered-markov-prod-cpt.md)

- [D-separation is compositional](union-right.md)

- [D-separation is weakly transitive](weak-transitivity.md)
