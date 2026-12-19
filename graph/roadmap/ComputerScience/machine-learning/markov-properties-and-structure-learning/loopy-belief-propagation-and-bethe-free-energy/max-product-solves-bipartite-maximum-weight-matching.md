# Max-product belief propagation solves maximum weight bipartite matching

On a weighted complete bipartite graph with a unique optimal perfect matching, max-product belief propagation recovers that matching after a number of rounds controlled by the weight gap.

**Theorem (Bayati–Shah–Sharma).** Let $K_{n,n}$ have edge weights $w_{ij}\in\mathbb R$ and suppose the maximum weight perfect matching $M^\ast$ is unique, with gap $\varepsilon=w(M^\ast)-\max_{M\neq M^\ast}w(M)>0$ and $w^\ast=\max_{ij}|w_{ij}|$. Consider the graphical model on permutations $\pi$ with $p(\pi)\propto\exp(\sum_i w_{i\pi(i)})$ restricted to perfect matchings, written with pairwise compatibility factors between the variable of each left vertex and each right vertex. Then the max-product algorithm with zero initial messages has, for every $k\ge\lceil 2nw^\ast/\varepsilon\rceil$, estimates at iteration $k$ that equal $M^\ast$. The proof relates max-product estimates to the linear-programming relaxation of bipartite matching, which is tight.

## Expansion

Unrolling max-product gives computation trees whose optimal assignments are alternating trees; if the estimate disagreed with $M^\ast$ after $k$ rounds, an alternating path of length about $k$ would exist, contradicting the weight gap after $2nw^\ast/\varepsilon$ rounds. A good expansion adds pages for the matching graphical model, computation trees of max-product, alternating paths and the integrality of the bipartite matching polytope.

## Depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)

## Proof depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Max-product decoding attains the max-product value](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/weight-decode.md)

## Sources

- M. Bayati, D. Shah, M. Sharma, *Max-product for maximum weight matching: convergence, correctness, and LP duality*, IEEE Transactions on Information Theory 54(3):1241-1251, 2008. Theorem 1. <https://doi.org/10.1109/TIT.2007.915695>
