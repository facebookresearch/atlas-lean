# Average rank distance over extensions

Let $A,B$ be top-$k$ lists for a positive integer $k$, with extension sets
$E_A,E_B$ on the union of their items. Take $d$ to be Kendall's distance $K$
or Spearman's footrule $F$ on permutations of that union. The average
distance weights all extension pairs equally:

$$
d_{\mathrm{avg}}(A,B)=\frac{1}{|E_A||E_B|}\sum_{\sigma\in E_A}\sum_{\pi\in E_B}d(\sigma,\pi).
$$

## Depends on

- [Top lists and their extensions](top-k-list.md)
- [Rank distances on permutations](permutation-rank-distances.md)

## Sources

- R. Fagin, R. Kumar and D. Sivakumar, [*Comparing Top $k$ Lists*](https://www.biz.uiowa.edu/faculty/nstreet/Fagin03.pdf), SIAM Journal on Discrete Mathematics 17(1), 2003, §3.1, p. 139 and §3.2, p. 143.
