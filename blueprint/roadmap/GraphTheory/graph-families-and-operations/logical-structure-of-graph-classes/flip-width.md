# Flip-width

The *radius-$r$ flip-width* $\mathrm{fw}_r(G)$ of a finite simple graph $G$ is the least integer $k\ge 1$ for which the flipper has a winning strategy in the following game. The radius $r$ is a nonnegative integer or $\infty$.

The runner chooses a starting vertex $v_0$, and $G_0=G$. In round $i\ge 1$:

1. The flipper announces a [$k$-flip](flip-width-partition-flips.md) $G_i$ of the **original** graph $G$.
2. Knowing $G_i$, the runner moves from $v_{i-1}$ to $v_i$ along a path of length at most $r$ in the **previous** graph $G_{i-1}$. The runner may stay put; for $r=\infty$ there is no length bound.
3. The flipper wins if $v_i$ is isolated in $G_i$. Otherwise play continues.

A class $\mathcal C$ has *bounded flip-width* if, for every finite radius $r$, there is a bound $c_r$ such that $\mathrm{fw}_r(G)\le c_r$ for every $G\in\mathcal C$. The bound may depend on $r$.

## Depends on

- [Partition flips of a graph](flip-width-partition-flips.md)

## Proof depends on

## Related results

For the relation between infinite-radius flip-width and clique-width, see item 4 of [Classes of bounded expansion, clique-width or twin-width have bounded flip-width](bounded-flip-width-contains-bounded-expansion-and-twin-width.md).

## Sources

- S. Toruńczyk, [“Flip-width: Cops and Robber on dense graphs”](https://doi.org/10.1109/FOCS57990.2023.00045), FOCS 2023. [Full version, arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3), §3.1 (conventions), §5 (flipper game and Definitions 5.2–5.3), and §7, opening paragraph (comparison with clique-width).
