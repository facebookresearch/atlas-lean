# B-value of a node

Consider the nodes $(h, i)$, $h \ge 0$ and $1 \le i \le 2^h$, of the infinite binary tree, whose nodes are those of
every [tree of coverings](../trees-of-coverings/tree-of-coverings.md), the children of $(h, i)$ being
$(h + 1, 2i - 1)$ and $(h + 1, 2i)$. Let $\mathcal T$ be a
[finite](../../../../../../../../SetTheory/finite-sets/finite-set.md) set of nodes and let $u$ give every node $(h, i)$ a
value $u_{h,i}$ in the extended real line $[-\infty, +\infty]$. The *B-values* for $\mathcal T$ and $u$ are

$$
B_{h,i} = \min\big\{u_{h,i}, \ \max\{B_{h+1, 2i-1}, B_{h+1, 2i}\}\big\}
  \quad \text{if } (h, i) \in \mathcal T, \qquad B_{h,i} = +\infty \quad \text{otherwise}.
$$

If $\mathcal T$ is empty, $B_{h,i} = +\infty$ for every node. If $\mathcal T$ is nonempty, the B-values of the nodes of
$\mathcal T$ are defined by induction on the depth, from the largest depth of a node of $\mathcal T$, the
[maximum](../../../../../../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/max.md) of the nonempty finite
set of these depths, downward, the children of a node of that largest depth not being in $\mathcal T$.

## Remarks

The source computes the B-values from U-values, which lie in $\mathbb R \cup \{+\infty\}$, a special case. In the formal
statement, the nodes are stored with indices counted from $0$: the node $(h, i)$ is stored as $(h, i - 1)$, so that the
children $(h + 1, 2i - 1)$ and $(h + 1, 2i)$ of $(h, i)$ are stored as $(h + 1, 2(i - 1))$ and $(h + 1, 2(i - 1) + 1)$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, the recursive definition of $B_{h,i}(n)$ from the
  U-values $U_{h,i}(n)$ and the tree $\mathcal T_n$.
