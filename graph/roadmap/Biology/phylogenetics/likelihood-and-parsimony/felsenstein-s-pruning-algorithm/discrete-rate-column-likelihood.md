# Site likelihood under a discrete mixture of rates

Let $T$ be a rooted binary tree with nonnegative branch lengths and leaf labels in a set $A$.
Let $S$ be a finite nonempty state set, $Q$ a real rate matrix on $S$ (nonnegative off-diagonal
entries and zero row sums), and $\pi$ a root distribution on $S$ with nonnegative entries summing
to one. A column $c:A\to S$ specifies the observed state at each leaf.

Choose one category for the whole site, independently of the root state. The categories are
$k=0,\ldots,K-1$ for a positive integer $K$, with real rates $r_k$ and probabilities $w_k$ satisfying

$$r_k>0,\qquad w_k\ge 0,\qquad \sum_k w_k=1,\qquad \sum_k w_k r_k=1.$$

Write $L_k(c)$ for the [column likelihood](column-lik.md) on $T$ with generator $r_k Q$ and
root distribution $\pi$. Each branch of length $t$ has transition matrix $\exp((r_k t)Q)$.
The leaf weight for label $a$ and state $s$ is $1$ if $s=c(a)$ and $0$ otherwise.
One [pruning pass](likelihood-eq-sum-prune.md) per category gives the partial likelihoods at the
root, weighted by $\pi$ in $L_k(c)$.

The **discrete-rate site likelihood** is the [finite mixture](../../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/mixture-lik.md)

$$M(c)=\sum_{k=0}^{K-1}w_k L_k(c).$$

The homogeneous model is the one-category choice $w_0=r_0=1$. The mean-rate convention uses
branch lengths in expected substitutions per site when the underlying model already uses those units.

## Depends on

- [Tree with branch lengths](branch-length-tree.md)
- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Column likelihood](column-lik.md)
- [Finite mixture likelihood](../../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/mixture-lik.md)

## Sources

- [ATLAS, *Site likelihoods under discrete rate heterogeneity*](https://github.com/facebookresearch/atlas-lean/blob/578db7049da4694ffa7995b9d798b47f4941e429/graph/roadmap/Biology/phylogenetics/likelihood-and-parsimony/felsenstein-s-pruning-algorithm/discrete-rate-heterogeneity-mixtures-of-site-lik.md), opening paragraph and displayed formula (rate and weight conventions).
- ATLAS, `BranchLengthTree.columnLik`, `NestedMixtureLRT.mixtureLik`, [rescaling the generator](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-smul.md) and [the site likelihood by pruning](likelihood-eq-sum-prune.md).
- Literature credit from the roadmap: Z. Yang, *Maximum likelihood phylogenetic estimation from DNA sequences with variable rates over sites: approximate methods*, Journal of Molecular Evolution 39 (1994), pp. 306–314, DOI 10.1007/BF00160154 (not read; unverified).
