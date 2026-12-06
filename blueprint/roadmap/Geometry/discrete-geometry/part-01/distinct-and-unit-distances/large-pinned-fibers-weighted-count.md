# Counting ordered pairs in large pinned-distance fibers

Let $P$ be a finite subset of a metric space and let $t$ be a natural number. For $x\in P$ let $D_x$ be the set of distances $d(y,x)$ for $y\in P\setminus\{x\}$, and for $r\in D_x$ let $F_x(r)=\{y\in P\setminus\{x\}:d(y,x)=r\}$. Then

$$
\#\{(x,y)\in P\times P:y\ne x,\ \#F_x(d(y,x))\ge t\}
=\sum_{x\in P}\ \sum_{\substack{r\in D_x\\ \#F_x(r)\ge t}}\#F_x(r).
$$

## Expansion

Statement prerequisites:

- [Distinct distances from a pin](distinct-distances-from.md)

## Remarks

For a fixed $x$, restrict $P\setminus\{x\}$ to the partners $y$ with $\#F_x(d(y,x))\ge t$ and count that set by the fibers of $y\mapsto d(y,x)$. The image consists of exactly the displayed radii. The restriction keeps each qualifying fiber in full, so it contributes its cardinality, not one. Summing over $x$ counts each ordered pair once. For empty sets and singletons both sides are zero.

## Sources

- The mathlib Community, [*mathlib4*, `Finset.card_eq_sum_card_image`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L1017-L1023), for counting a finite set by the fibers over its image.
- [Atlas, `distinctDistancesFrom`](https://github.com/facebookresearch/atlas-lean/blob/4c0f3fec8fbe595391443944eb3a072f798dca33/MathlibExt/Geometry/Metric.lean#L71-L75), for the distances from a pin after excluding the pin itself.
