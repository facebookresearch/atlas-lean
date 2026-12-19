# Kendall distance with a penalty for missing pairs

Let $A,B$ be top-$k$ lists, $k$ a positive integer, and fix a real penalty
$0\le p\le 1$. In each list, a listed item precedes every absent item;
two listed items follow their rank order. The list leaves the order of two
absent items undetermined.

The distance $K^{(p)}(A,B)$ sums one charge for each unordered pair of
distinct items in the union of the two lists. Charge $p$ if one list leaves
the order undetermined. Otherwise charge $1$ if the two orders disagree and
$0$ if they agree.

## Depends on

- [Top lists and their extensions](top-k-list.md)

## Sources

- R. Fagin, R. Kumar and D. Sivakumar, [*Comparing Top $k$ Lists*](https://www.biz.uiowa.edu/faculty/nstreet/Fagin03.pdf), SIAM Journal on Discrete Mathematics 17(1), 2003, §3.1, cases 1-4, pp. 139-140.
