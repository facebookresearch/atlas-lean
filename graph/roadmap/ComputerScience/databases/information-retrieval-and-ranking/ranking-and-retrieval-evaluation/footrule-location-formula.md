# Fixed-location footrule in terms of the overlap

For top-$k$ lists $A,B$ of positive length $k$, let $Z=D_A\cap D_B$,
$z=|Z|$, $S=D_A\setminus D_B$ and $T=D_B\setminus D_A$. For real $\ell>k$,

$$
F^{(\ell)}(A,B)=2(k-z)\ell+\sum_{i\in Z}|A(i)-B(i)|-\sum_{i\in S}A(i)-\sum_{i\in T}B(i).
$$

## Depends on

- [Top lists and their extensions](top-k-list.md)
- [Footrule with a common rank for missing items](footrule-location.md)

## Sources

- R. Fagin, R. Kumar and D. Sivakumar, [*Comparing Top $k$ Lists*](https://www.biz.uiowa.edu/faculty/nstreet/Fagin03.pdf), SIAM Journal on Discrete Mathematics 17(1), 2003, Lemma 3.5, p. 144.
