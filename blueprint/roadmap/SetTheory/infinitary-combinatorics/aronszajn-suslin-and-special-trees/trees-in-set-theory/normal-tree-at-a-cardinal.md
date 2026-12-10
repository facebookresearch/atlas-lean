# Normal tree at a cardinal

Let $\kappa$ be a cardinal and $(T, \le)$ a partial order whose strict order $<$ is well-founded; write $\operatorname{rank}(x)$ for the rank of $x \in T$ in $<$ and $\operatorname{Lev}_a(T)$ for the [$a$-th level](level-of-a-well-founded-partial-order.md). Then $T$ is a *normal tree at $\kappa$* if:

1. $T$ is a [tree at $\kappa$](tree-at-a-cardinal.md): for every $x \in T$ the set $\{y \in T : y < x\}$ is a chain; every $x \in T$ lies in $\operatorname{Lev}_a(T)$ for some ordinal $a$ less than the initial ordinal of $\kappa$; and for every such ordinal $a$ the level $\operatorname{Lev}_a(T)$ is nonempty and has cardinality less than $\kappa$;
2. $T$ has a root: there is $r \in T$ with $r \le x$ for every $x \in T$;
3. every node has extensions on every higher level below $\kappa$: for every $x \in T$ and every ordinal $b$ with $\operatorname{rank}(x) < b$ and $b$ less than the initial ordinal of $\kappa$, there is $y \in T$ with $x < y$ and $\operatorname{rank}(y) = b$;
4. every node splits: for every $x \in T$ there are $y, z \in T$ with $x < y$, $x < z$, $y \not\le z$ and $z \not\le y$.
