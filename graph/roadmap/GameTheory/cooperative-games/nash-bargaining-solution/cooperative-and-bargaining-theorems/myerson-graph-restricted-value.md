# Myerson value of graph-restricted games

Myerson showed that for TU games with communication graphs, the only allocation rule that is efficient on each connected component and treats the two endpoints of any link equally is the Shapley value of the graph-restricted game.

**Setting.** Fix a TU game $(N,v)$ with finite $N$. Let $\mathcal{G}$ be the set of communication graphs on $N$ (sets of links $\{i,j\}$, $i\ne j$), $N/g$ the partition of $N$ into components of $g$, and $v^g$ the graph-restricted game. An allocation rule is a map $Y:\mathcal{G}\to\mathbb{R}^N$. It is component efficient if $\sum_{i\in T}Y_i(g)=v(T)$ for all $g$ and $T\in N/g$, and fair if for all $g$ and links $\{i,j\}\in g$

$$
Y_i(g)-Y_i(g\setminus\{i,j\})=Y_j(g)-Y_j(g\setminus\{i,j\}).
$$

**Theorem (Myerson 1977).** There is a unique component efficient and fair allocation rule, namely

$$
Y(g)=\mathrm{Sh}(N,v^g)\qquad\text{for all }g\in\mathcal{G}.
$$

If $v$ is superadditive, this rule is stable: $Y_i(g)\ge Y_i(g\setminus\{i,j\})$ and $Y_j(g)\ge Y_j(g\setminus\{i,j\})$ for every link $\{i,j\}\in g$.

## Depends on

- [Graph-restricted game](graph-restricted-game.md)

## Proof depends on

None.

## Sources

- Myerson, R. B. (1977). Graphs and cooperation in games. Mathematics of Operations Research 2, 225-229. [doi:10.1287/moor.2.3.225](https://doi.org/10.1287/moor.2.3.225)
