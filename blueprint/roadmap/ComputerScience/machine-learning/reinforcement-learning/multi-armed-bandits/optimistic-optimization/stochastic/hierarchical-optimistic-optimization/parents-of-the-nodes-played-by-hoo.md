# The tree of HOO contains the parent of each of its nodes

Let $(P_{h,i})$ be a [tree of coverings](../trees-of-coverings/tree-of-coverings.md) of a measurable space $\mathcal X$
whose regions are all nonempty, and consider [HOO](hoo.md) with parameters $\nu_1 > 0$ and $0 < \rho < 1$, any
tie-breaking rule and any point kernels. Whatever the rewards, for every $n \ge 0$, every node of
$\mathcal T_n = \{(0, 1)\} \cup \{(H_t, I_t) : 1 \le t \le n\}$ other than the root $(0, 1)$ has its parent in
$\mathcal T_n$.

## Proof

By induction on $n$; $\mathcal T_0 = \{(0, 1)\}$. In round $n \ge 1$, the walk starts at the root, which is in
$\mathcal T_{n-1}$, and moves from a node to one of its children only while the current node is in $\mathcal T_{n-1}$;
so the first node it reaches outside $\mathcal T_{n-1}$, the node $(H_n, I_n)$, is a child of a node of
$\mathcal T_{n-1} \subseteq \mathcal T_n$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, where the selection follows a path from the root
  to an inner node with only one child or a leaf and then takes a child $(H_n, I_n)$ of the latter; the statement is
  immediate from this construction.

## Depends on

- [Tree of coverings](../trees-of-coverings/tree-of-coverings.md)
- [Hierarchical optimistic optimization (HOO)](hoo.md)
