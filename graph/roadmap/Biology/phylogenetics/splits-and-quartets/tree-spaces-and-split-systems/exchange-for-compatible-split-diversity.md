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

- [Splits that a further element separates](splits-that-a-further-element-separates.md), for the two set differences and the two increments
- [Sides of compatible splits that isolate different elements are disjoint](sides-of-compatible-splits-that-isolate-elements.md), for the element $b$
- [Comparing finite sums when the extra terms are nonnegative](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum-of-subset-of-nonneg.md)

## Expansion

The two steps have pages, listed first above. It remains to compare the exchange with the one behind the greedy algorithm for phylogenetic diversity in M. Steel, *Syst. Biol.* 54 (2005), 527–529, doi:10.1080/10635150590947023.

## Sources

- [Compatible splits](../splits-compatibility-ultrametrics-and-upgma/compatible.md) and [Split-based phylogenetic diversity game](../../phylogenetic-diversity/split-pdgame.md), for the compatibility and scoring conventions. The simultaneous exchange result is derived here.
