# A static upper bound for the optimal BST cost

Fix $n\ge 1$ and an initial [strict binary search tree $T_0$ containing each key in $\{1,\dots,n\}$](tree.md). For a sequence $X$ of $m$ requests from this key set, let $\mathrm{OPT}_{T_0}(X)$ be the [offline minimum cost](is-offline-minimum.md) over plans from $T_0$ in the [binary search tree access model](the-binary-search-tree-access-model.md), including one unit per request. Then

$$m\le \mathrm{OPT}_{T_0}(X)\le m\bigl(\lfloor\log_2 n\rfloor+1\bigr)+6(n-1),$$

so the additive term is $O(n)$, uniformly in $T_0$ and $X$.

## Sources

- J. Iacono, "In pursuit of the dynamic optimality conjecture", in *Space-Efficient Data Structures, Streams, and Algorithms*, LNCS 8066, Springer, 2013; <https://arxiv.org/abs/1306.0207>
