# Near metrics on top lists

A distance measure $d$ on top lists is a near metric if one real constant
$c>0$ works for every positive integer $k$, every integer $m\ge 2$ and every
sequence $A_0,\ldots,A_m$ of top-$k$ lists in the following inequality:

$$
d_k(A_0,A_m)\le c\sum_{j=1}^m d_k(A_{j-1},A_j).
$$

## Depends on

- [Top lists and their extensions](top-k-list.md)
- [Distance measures on top lists](top-k-distance-measure.md)

## Sources

- R. Fagin, R. Kumar and D. Sivakumar, [*Comparing Top $k$ Lists*](https://www.biz.uiowa.edu/faculty/nstreet/Fagin03.pdf), SIAM Journal on Discrete Mathematics 17(1), 2003, Definitions 4.1-4.2, p. 146 and Definition 4.5 with footnote 2, p. 148.
