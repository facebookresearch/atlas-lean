# A number of sites that suffices to reconstruct a tree from its short quartets

Let $T$ be a binary tree with $n \ge 4$ labelled leaves and a probability $p(e)$ for each edge, where $f \le p(e) \le g$ with $0 < f \le g < \frac12$. At each of $k$ sites the vertices of $T$ get one of two states: one vertex has a uniformly distributed state, and along each edge $e$ the state changes with probability $p(e)$, independently for all edges and sites. This is the two-state model of Neyman, also called the Cavender–Farris–Neyman model. Only the states at the leaves are observed.

There is a method that assigns a binary tree to the observed states and does not use $f$, $g$, the probabilities or the [depth](depth-and-short-quartets-of-a-binary-tree.md) of $T$, with the following property. If

$$
k \ge \frac{96 \log n}{(1 - \sqrt{1 - 2 f})^2 \, (1 - 2 g)^{4 \operatorname{depth}(T) + 6}},
$$

then it returns $T$ with a probability of at least $1 - \frac1n$.

**The method.** For leaves $i, j$ let $\hat\theta_{ij}$ be the fraction of the sites at which their states agree minus the fraction at which they differ. For $t > 0$ let $Q_t$ be the set of the splits $ij | kl$ of four leaves such that all six numbers $\hat\theta$ between these leaves are at least $t$, and

$$
\hat\theta_{ij} \hat\theta_{kl} > \max ( \hat\theta_{ik} \hat\theta_{jl}, \ \hat\theta_{il} \hat\theta_{jk} ) .
$$

Take the largest $t$ among the positive numbers $\hat\theta_{ij}$ for which at most one binary tree displays all splits of $Q_t$. If there is exactly one, return it. In all other cases return any binary tree.

No bound for the running time is claimed. The dyadic closure method of the source has a bound of the same form with another constant.

## Depends on

- [Depth and short quartets of a binary tree](depth-and-short-quartets-of-a-binary-tree.md)
- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
- [Tree displaying a quartet](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/displays-quartet.md)
- [Symmetric two-state model on a branch](../pulley-principle-logdet-distances-and-felsenstei/two-state.md)

## Proof depends on

- [Depth and short quartets of a binary tree](depth-and-short-quartets-of-a-binary-tree.md)
- [The short quartets determine a binary tree](short-quartets-determine-a-binary-tree.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Expansion

A good expansion shows that all splits in $Q_t$ are correct for $t$ above a certain value, and that at this value $Q_t$ contains the splits of all short quartets.

## Sources

- P. L. Erdős, M. A. Steel, L. A. Székely and T. J. Warnow, "A few logs suffice to build (almost) all trees (I)", *Random Struct. Algorithms* 14 (1999), 153–184, <https://doi.org/10.1002/(sici)1098-2418(199903)14:2%3C153::aid-rsa3%3E3.0.co;2-r>, Theorem 9 (not read; unverified), for the dyadic closure method.

The method given here and the proof are derived here.
