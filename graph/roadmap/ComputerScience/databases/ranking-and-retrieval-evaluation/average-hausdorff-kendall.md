# Average and Hausdorff Kendall distances use half penalty

For any two top-$k$ lists $A,B$ of the same positive length $k$, the average
and Hausdorff Kendall distances over extensions to their union satisfy

$$
K_{\mathrm{avg}}(A,B)=K^{(1/2)}(A,B)=K_{\mathrm{Haus}}(A,B).
$$

## Depends on

- [Top lists and their extensions](top-k-list.md)
- [Average rank distance over extensions](average-extension-distance.md)
- [Hausdorff rank distance over extensions](hausdorff-extension-distance.md)
- [Kendall distance with a penalty for missing pairs](kendall-penalty.md)

## Sources

- R. Fagin, R. Kumar and D. Sivakumar, [*Comparing Top $k$ Lists*](https://www.biz.uiowa.edu/faculty/nstreet/Fagin03.pdf), SIAM Journal on Discrete Mathematics 17(1), 2003, Proposition 3.4, pp. 142-143.
