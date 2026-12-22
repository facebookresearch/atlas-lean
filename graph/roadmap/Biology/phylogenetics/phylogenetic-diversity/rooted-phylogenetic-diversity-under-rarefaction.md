# Mean and variance of rooted phylogenetic diversity under rarefaction

Fix a finite rooted tree with nonnegative branch lengths and $n$ labelled observations (marks) on the tree. Several marks may be at one location. Subdivide the tree at the marks and at its vertices. For a resulting edge segment $i$ of length $\ell_i$, let $D_i$ be the labels on its distal side, away from the root. Sample a uniform $k$-element subset of the labels, without replacement, where $1\le k<n$. Let $Y$ be the length of the smallest subtree containing the root and the sampled marks.

For a set of labels $A$, put $q(A)=\binom{n-|A|}{k}/\binom nk$, interpreting an upper index smaller than $k$ as giving zero. By the [Marked items in a uniform random sample](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md), $q(A)$ is the probability of missing $A$. Then

$$\mathbb E Y=\sum_i \ell_i(1-q(D_i)),\qquad \operatorname{Var}(Y)=\sum_{i,j}\ell_i\ell_j\bigl(q(D_i\cup D_j)-q(D_i)q(D_j)\bigr).$$

Indeed, segment $i$ contributes its length exactly when the sample hits $D_i$. The covariance of the two hit indicators equals that of the corresponding miss indicators. Missing both sets means missing their union, giving the summand above. The double sum is over ordered pairs including $i=j$. This is the rooted convention: a single sampled mark contributes its distance from the root, not the zero length of its unrooted spanning subtree.

## Depends on

- [Marked items in a uniform random sample](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md)

## Proof depends on

- [Variance of a finite sum](../../../Probability/moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md)

## Sources

- [The mean and variance of phylogenetic diversity under rarefaction](<https://doi.org/10.1111/2041-210x.12042>), Methods, Definitions 1–2, equations (1)–(3) and the concluding formulas under ‘Rooted phylogenetic diversity’. Sampling marked observations without replacement and weighting the first two moments of segment-inclusion indicators by branch lengths.
