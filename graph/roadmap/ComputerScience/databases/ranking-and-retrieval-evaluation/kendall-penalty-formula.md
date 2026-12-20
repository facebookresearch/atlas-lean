# Kendall penalty in terms of the overlap

For top-$k$ lists $A,B$ of positive length $k$, let $Z=D_A\cap D_B$,
$z=|Z|$, $S=D_A\setminus D_B$ and $T=D_B\setminus D_A$. Let $I$ count the
unordered pairs of distinct items of $Z$ that $A$ and $B$ order oppositely.
For real $0\le p\le 1$,

$$
K^{(p)}(A,B)=(k-z)((2+p)k-pz+1-p)+I-\sum_{i\in S}A(i)-\sum_{i\in T}B(i).
$$

## Depends on

- [Top lists and their extensions](top-k-list.md)
- [Kendall distance with a penalty for missing pairs](kendall-penalty.md)

## Sources

- R. Fagin, R. Kumar and D. Sivakumar, [*Comparing Top $k$ Lists*](https://www.biz.uiowa.edu/faculty/nstreet/Fagin03.pdf), SIAM Journal on Discrete Mathematics 17(1), 2003, Lemma 3.1 and (1)-(4), pp. 140-141.
