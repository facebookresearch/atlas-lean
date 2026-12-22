# Mean and variance of unrooted phylogenetic diversity under rarefaction

Place $n$ labeled marks on a finite tree with nonnegative edge lengths. Marks may coincide and may lie inside an edge. Choose a uniform $k$-element subset of the labels without replacement, with $1\leq k<n$. Let $Y$ be the length of the smallest connected subtree containing the chosen marks. Unlike [rooted diversity](rooted-phylogenetic-diversity-under-rarefaction.md), this definition does not require the subtree to contain a designated root.

Subdivide at every mark and vertex. Cutting the interior of segment $i$, of length $\ell_i$, partitions the labels into sets $A_i,B_i$. For a label set $S$, write $q(S)=\binom{n-|S|}{k}/\binom nk$, with numerator zero when $n-|S|<k$. Put $p_i=1-q(A_i)-q(B_i)$. Then

$$\mathbb E[Y]=\sum_i\ell_i p_i,\qquad \operatorname{Var}(Y)=\sum_{i,j}\ell_i\ell_j\bigl(p_{ij}-p_i p_j\bigr).$$

Here $p_{ii}=p_i$. For distinct segments $i,j$, let $O_{i,j}$ be the labels on the side of $i$ **not** containing the interior of $j$, and define $O_{j,i}$ symmetrically. The joint inclusion probability is

$$p_{ij}=1-q(O_{i,j})-q(O_{j,i})+q(O_{i,j}\cup O_{j,i}).$$

A segment lies in the spanning subtree exactly when the sample hits both sides of it. Since $k>0$, the events of missing the two sides of one segment are mutually exclusive. For two distinct segments, both are included exactly when each of their two outer sides receives a mark. Inclusion–exclusion therefore gives $p_{ij}$ above; summing covariances of the length-weighted indicators gives the variance, with both orders of each off-diagonal pair included. In particular, a single sampled mark spans length zero regardless of its distance from a chosen root.

## Depends on

## Proof depends on

- [Marked items in a uniform random sample](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md)
- [Variance of a finite sum](../../../Probability/moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md)

## Sources

- D. A. Nipperess and F. A. Matsen IV, [The mean and variance of phylogenetic diversity under rarefaction](<https://doi.org/10.1111/2041-210X.12042>), *Methods in Ecology and Evolution* 4 (2013), 566–572. Definitions 1–2 and equations (1)–(5) give the marked-tree model, the two-sided segment probability, and the mean. The Appendix derives the diagonal and distinct-segment joint moments used in the covariance sum. [Journal text, author-hosted copy](<https://matsen.fhcrc.org/papers/nipperess2013mean.pdf>).
