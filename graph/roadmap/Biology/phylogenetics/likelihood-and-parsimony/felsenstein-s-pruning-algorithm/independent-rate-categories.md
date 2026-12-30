# Alignment likelihood with independent rate categories at the sites

Let $I$ be a finite set of sites and $T$ a rooted binary tree with nonnegative branch lengths
and leaf labels in a set $A$. Fix a finite nonempty state set $S$, a real matrix $Q$ on $S$ with
nonnegative off-diagonal entries and zero row sums, and a root distribution $\pi$ on $S$ with
nonnegative entries summing to one. For each $i\in I$ let $c_i:A\to S$ be the observed column.

Use the same [discrete-rate model](discrete-rate-column-likelihood.md) at every site. For an integer
$K>0$ let $C=\{0,\ldots,K-1\}$. The real rates and weights satisfy $r_k>0$, $w_k\ge 0$,
$\sum_{k\in C}w_k=1$ and $\sum_{k\in C}w_k r_k=1$. Sites evolve independently, each drawing
its own category with probabilities $w_k$ independently of its root state. Write $L_k(c_i)$ for
the column likelihood on $T$ with generator $r_k Q$ and root distribution $\pi$, and $M(c_i)$
for the discrete-rate site likelihood.

The alignment likelihood summed over category assignments equals the product of the site likelihoods:

$$\sum_{a:I\to C}\prod_{i\in I}\bigl(w_{a(i)} L_{a(i)}(c_i)\bigr)=\prod_{i\in I}M(c_i).$$

For an empty alignment both sides are $1$.

## Depends on

- [Tree with branch lengths](branch-length-tree.md)
- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Column likelihood](column-lik.md)
- [Site likelihood under a discrete mixture of rates](discrete-rate-column-likelihood.md)

## Proof depends on

- [Finite mixture likelihood](../../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/mixture-lik.md)
- Mathlib's `Fintype.prod_sum`.

## Sources

- [ATLAS, *Site likelihoods under discrete rate heterogeneity*](https://github.com/facebookresearch/atlas-lean/blob/578db7049da4694ffa7995b9d798b47f4941e429/graph/roadmap/Biology/phylogenetics/likelihood-and-parsimony/felsenstein-s-pruning-algorithm/discrete-rate-heterogeneity-mixtures-of-site-lik.md), paragraph following the display (independent sites).
- Mathlib, [`Fintype.prod_sum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Ring/Finset.lean#L308-L309), with entries $w_k L_k(c_i)$.
