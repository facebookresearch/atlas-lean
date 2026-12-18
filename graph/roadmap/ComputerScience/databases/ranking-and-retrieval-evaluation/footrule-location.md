# Footrule with a common rank for missing items

Let $A,B$ be top-$k$ lists for a positive integer $k$ and let $\ell>k$ be
real. On $D=D_A\cup D_B$, put $r_A(i)=A(i)$ for $i\in D_A$ and
$r_A(i)=\ell$ otherwise. Define $r_B$ the same way for $B$. The footrule
with location $\ell$ and its special case $F^*$ are

$$
F^{(\ell)}(A,B)=\sum_{i\in D}|r_A(i)-r_B(i)|,\qquad F^*=F^{(k+1)}.
$$

## Depends on

- [Top lists and their extensions](top-k-list.md)

## Sources

- R. Fagin, R. Kumar and D. Sivakumar, [*Comparing Top $k$ Lists*](https://www.biz.uiowa.edu/faculty/nstreet/Fagin03.pdf), SIAM Journal on Discrete Mathematics 17(1), 2003, §3.2, pp. 143-144.
