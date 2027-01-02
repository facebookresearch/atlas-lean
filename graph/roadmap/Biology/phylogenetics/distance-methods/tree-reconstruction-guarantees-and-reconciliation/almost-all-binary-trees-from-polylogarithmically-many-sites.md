# Almost all binary trees are reconstructed from polylogarithmically many sites

Let $0 < f \le g < \frac12$ and $a = 4 \log_2 \frac{1}{1 - 2 g}$, and for $n \ge 4$ let

$$
K(n) = \frac{96}{(1 - \sqrt{1 - 2 f})^2 \, (1 - 2 g)^{10}} \, (\log_2 n)^a \, \log n .
$$

Among the unrooted binary trees with $n$ labelled leaves, all but a fraction of at most $\frac{4 (1 + 2 \log_2 n)}{n}$ have the following property. For all edge probabilities in $[f, g]$ and every $k \ge K(n)$, the [method that uses short quartets](reconstruction-from-short-quartets-in-the-two-state-model.md) returns the tree from the states of its leaves at $k$ independent sites of the two-state model with a probability of at least $1 - \frac1n$.

So for fixed $f$ and $g$ a number of sites that is polylogarithmic in $n$ is enough for almost all trees with respect to the uniform distribution.

This is not a statement on all trees, and it does not follow for the Yule–Harding distribution. The number of sites in the bound for the method grows exponentially with the depth of the tree. For a balanced tree it is polynomial in $n$. It is at least $n^{a/8}$ with a probability that tends to $1$ for a Yule–Harding tree, by the [lower bound for its depth](depth-of-uniform-and-yule-harding-trees.md).

## Depends on

- [A number of sites that suffices to reconstruct a tree from its short quartets](reconstruction-from-short-quartets-in-the-two-state-model.md)
- [Depth and short quartets of a binary tree](depth-and-short-quartets-of-a-binary-tree.md)
- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)

## Proof depends on

- [The number of sites for trees of small depth](number-of-sites-for-trees-of-small-depth.md), with $c=1$, and item 2 for the last remark
- [A number of sites that suffices to reconstruct a tree from its short quartets](reconstruction-from-short-quartets-in-the-two-state-model.md)
- [The depth of uniform random trees and of Yule–Harding trees](depth-of-uniform-and-yule-harding-trees.md)

## Expansion

The number of sites for one tree whose depth is at most $\log_2\log_2n+1$ has a page, listed above, and the bound for the depth of a uniform random tree says how many trees satisfy this. It remains to compare the statement with Theorems 9 and 10 of the source.

## Related topics

- [Steel's conjecture: logarithmic sequence length below the Kesten–Stigum threshold](steels-conjecture-o-log-n-sequence-length-suffices-below-the-kesten-st.md): edge probabilities for which a number of sites of the order $\log n$ is enough for all trees

## Sources

- P. L. Erdős, M. A. Steel, L. A. Székely and T. J. Warnow, "A few logs suffice to build (almost) all trees (I)", *Random Struct. Algorithms* 14 (1999), 153–184, <https://doi.org/10.1002/(sici)1098-2418(199903)14:2%3C153::aid-rsa3%3E3.0.co;2-r>, Theorems 9 and 10 (not read; unverified), for the dyadic closure method and the uniform distribution.

The statement in this form and its proof are derived here.
