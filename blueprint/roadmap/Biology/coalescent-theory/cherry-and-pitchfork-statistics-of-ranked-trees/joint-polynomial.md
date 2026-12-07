# Joint Polynomial

Let $T_m$ consist of the distinct unordered ranked shapes of histories on $m+1$ leaves
($m$ internal ranks). The unweighted enumerator is

$$
P_m(x,v)=\sum_{t\in T_m}x^{c(t)}v^{r(t)},
$$

where $c$ counts cherries and $r$ pitchforks. Each shape contributes once, regardless of how
many labelings give it. For $m\ge 1$ the source's fixed-size term is $Y_m(x,v,z)=z^mP_m(x,v)/m!$,
where $z$ marks the $m$ internal ranks.
