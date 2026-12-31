# The number of sites for trees of small depth

Let $0<f\le g<\frac12$ and $a=4\log_2\frac1{1-2g}$. Let $T$ be a binary tree with $n\ge4$ labelled leaves, with edge probabilities in $[f,g]$, in the two-state model of the page on the [method that uses short quartets](reconstruction-from-short-quartets-in-the-two-state-model.md). Let

$$
B(T)=\frac{96\,\log n}{(1-\sqrt{1-2f})^2\,(1-2g)^{4\operatorname{depth}(T)+6}}
$$

be the number of sites that is enough for this method by that page.

1. Let $c\ge0$ be real. If $\operatorname{depth}(T)\le\log_2\log_2n+c$, then

    $$
    B(T)\le\frac{96}{(1-\sqrt{1-2f})^2\,(1-2g)^{4c+6}}\,(\log_2n)^a\,\log n .
    $$

    So the method returns $T$ with a probability of at least $1-\frac1n$ if the number of sites is at least the right side.
2. If $\operatorname{depth}(T)>\frac18\log_2n-1$, then $B(T)\ge n^{a/8}$.

For fixed $f$, $g$ and $c$ the bound in item 1 is polylogarithmic in $n$, and the one in item 2 is a power of $n$. Item 2 is on the number $B(T)$ only. It does not say that the method, or another method, needs so many sites.

## Depends on

- [A number of sites that suffices to reconstruct a tree from its short quartets](reconstruction-from-short-quartets-in-the-two-state-model.md)
- [Depth and short quartets of a binary tree](depth-and-short-quartets-of-a-binary-tree.md)

## Proof depends on

- [A number of sites that suffices to reconstruct a tree from its short quartets](reconstruction-from-short-quartets-in-the-two-state-model.md)

## Expansion

The statement and its proof are derived here. It remains to compare item 1 with the use of the depth in the article cited below.

## Sources

- P. L. Erdős, M. A. Steel, L. A. Székely and T. J. Warnow, "A few logs suffice to build (almost) all trees (I)", *Random Struct. Algorithms* 14 (1999), 153–184, <https://doi.org/10.1002/(sici)1098-2418(199903)14:2%3C153::aid-rsa3%3E3.0.co;2-r>, Theorems 9 and 10 (not read; unverified): background, for a number of sites in terms of the depth.
- The statement and its proof are derived here.
