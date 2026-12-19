# Allman-Rhodes identifiability of tree topology under covarion and mixture models

For phylogenetic models with hidden rate classes, including covarion rate-switching models and mixtures with fewer classes than states, the unrooted tree topology is generically identifiable from the joint distribution of leaf states.

Let $T$ be an unrooted binary tree with $n\ge4$ leaves and fix $\kappa\ge2$ observable states and $c<\kappa$ hidden classes. In the covarion model of the source, the process on $T$ is a continuous-time Markov chain on the $\kappa c$ pairs (state, class), with a root distribution on pairs and edge matrices $e^{t_eR}$ for one rate matrix $R$ of covarion form: within class $r$ the observable state changes by a rate matrix $Q_r$, and the class changes by a switching rate matrix $S$ independently of the state; leaves record only the observable state. In the $c$-class mixture model, $P=\sum_{r=1}^c w_rP_r$ with weights $w_r>0$ and $P_r$ general Markov distributions on $T$. For a split $A|B$, the flattening $\mathrm{Flat}_{A|B}(P)$ is the $\kappa^{\lvert A\rvert}\times\kappa^{\lvert B\rvert}$ matrix of leaf probabilities with rows indexed by states on $A$ and columns by states on $B$.

**Theorem (Allman–Rhodes, 2006).** Under the hypotheses above, for generic parameters in the source's covarion (or mixture) parameter space, every split $A|B$ of the leaf set with $\lvert A\rvert,\lvert B\rvert\ge2$ satisfies the rank conditions below; hence the set of splits of $T$, and so $T$, is determined by the leaf distribution:

$$
A|B\in\Sigma(T)\ \implies\ \operatorname{rank}\mathrm{Flat}_{A|B}(P)\le\kappa c,\qquad A|B\notin\Sigma(T)\ \implies\ \operatorname{rank}\mathrm{Flat}_{A|B}(P)>\kappa c\ \ \text{(generic)}.
$$

For a split not in $T$, some quartet $\{a,a',b,b'\}$ with $a,a'\in A$, $b,b'\in B$ induces an incompatible quartet split; the quartet flattening is obtained from $\mathrm{Flat}_{A|B}(P)$ by summing rows and columns, which does not increase rank, and it has generic rank at least $\kappa^2>\kappa c$. The statement concerns the topology; identifiability of the numerical parameters is a separate question not claimed here.

## Depends on

- [Edge flattenings of the general Markov model have rank at most the number of states](../../phylogenetic-invariants/flattening-rank-bound-for-the-general-markov-model.md)

## Proof depends on

- [Edge flattenings of the general Markov model have rank at most the number of states](../../phylogenetic-invariants/flattening-rank-bound-for-the-general-markov-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Covarion and finite-class mixture models as hidden-state Markov models on trees.
2. Rank of edge flattenings for true versus incompatible splits.
3. Generic identifiability of topology.

## Sources

- [E. S. Allman and J. A. Rhodes, *The Identifiability of Tree Topology for Phylogenetic Models, Including Covarion and Mixture Models*, Journal of Computational Biology (2006)](https://doi.org/10.1089/cmb.2006.13.1101)
