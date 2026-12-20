# Changing the Kendall penalty

For top-$k$ lists $A,B$ of any positive length $k$ and real penalties
$0\le p\le p'\le 1$,

$$
K^{(p)}(A,B)\le K^{(p')}(A,B)\le\frac{1+p'}{1+p}K^{(p)}(A,B).
$$

## Depends on

- [Top lists and their extensions](top-k-list.md)
- [Kendall distance with a penalty for missing pairs](kendall-penalty.md)

## Proof depends on

- [Kendall penalty in terms of the overlap](kendall-penalty-formula.md)

## Sources

- R. Fagin, R. Kumar and D. Sivakumar, [*Comparing Top $k$ Lists*](https://www.biz.uiowa.edu/faculty/nstreet/Fagin03.pdf), SIAM Journal on Discrete Mathematics 17(1), 2003, Theorem 5.3(3), pp. 150-152.
