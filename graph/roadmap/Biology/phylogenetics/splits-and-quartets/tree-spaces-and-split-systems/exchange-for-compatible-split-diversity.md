# A weight-independent exchange for compatible split diversity

Let $X$ be a finite set and $\mathcal S$ a set of pairwise compatible splits of $X$. Each split partitions $X$ into two nonempty sides. Two splits are compatible if some side of one is disjoint from some side of the other. For $W\subseteq X$, let $C(W)$ be the set of splits in $\mathcal S$ whose two sides both meet $W$. The split system may be empty, in which case the score is zero.

Let $A,B\subseteq X$ with $1\le |A|<|B|$ and $|B|\ge3$. There is an element $b\in B\setminus A$ such that

$$
C(B)\setminus C(B\setminus\{b\})
\subseteq C(A\cup\{b\})\setminus C(A).
$$

For this same $b$, every weighting $\lambda:\mathcal S\to[0,\infty)$ gives a split diversity $P_\lambda(W)=\sum_{\sigma\in C(W)}\lambda(\sigma)$ satisfying

$$
P_\lambda(B)-P_\lambda(B\setminus\{b\})
\le P_\lambda(A\cup\{b\})-P_\lambda(A).
$$

## Depends on

- [Split system](../../phylogenetic-diversity/is-split-system.md)
- [Compatible splits](../splits-compatibility-ultrametrics-and-upgma/compatible.md)
- [Split-based phylogenetic diversity game](../../phylogenetic-diversity/split-pdgame.md)

## Proof depends on

- [A map to a smaller finite set has a collision](../../../../Combinatorics/elementary-enumeration/pigeonhole-principle/a-map-to-a-smaller-finite-set-has-a-collision.md)
- [Comparing finite sums when the extra terms are nonnegative](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum-of-subset-of-nonneg.md)

## Expansion

- The existence of a single exchange element for the family of splits.
- The comparison of the two diversity increments for all nonnegative weightings.

## Sources

- [Compatible splits](../splits-compatibility-ultrametrics-and-upgma/compatible.md) and [Split-based phylogenetic diversity game](../../phylogenetic-diversity/split-pdgame.md), for the compatibility and scoring conventions. The simultaneous exchange result is derived here.
