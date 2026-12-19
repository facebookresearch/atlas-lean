# Hausdorff rank distance over extensions

Let $A,B$ be top-$k$ lists for a positive integer $k$, with extension sets
$E_A,E_B$ on the union of their items. Take $d$ to be Kendall's distance $K$
or Spearman's footrule $F$ on permutations of that union. The Hausdorff
distance between the two extension sets is

$$
d_{\mathrm{Haus}}(A,B)=\max\left\{
\max_{\sigma\in E_A}\min_{\pi\in E_B}d(\sigma,\pi),\quad
\max_{\pi\in E_B}\min_{\sigma\in E_A}d(\sigma,\pi)\right\}.
$$

## Depends on

- [Top lists and their extensions](top-k-list.md)
- [Rank distances on permutations](permutation-rank-distances.md)

## Sources

- R. Fagin, R. Kumar and D. Sivakumar, [*Comparing Top $k$ Lists*](https://www.biz.uiowa.edu/faculty/nstreet/Fagin03.pdf), SIAM Journal on Discrete Mathematics 17(1), 2003, §3.1, (5) and the union convention on p. 141, and §3.2, p. 144.
