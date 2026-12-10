# The region of a descendant lies in the region of the node

Let $(P_{h,i})$ be a [tree of coverings](tree-of-coverings.md) of a measurable space $\mathcal X$, with nodes $(h, i)$,
$h \ge 0$ and $1 \le i \le 2^h$. If $(g, j)$ is a [descendant](descendants-of-a-node.md) of a node $(h, i)$, then
$P_{g,j} \subseteq P_{h,i}$.

In the formal statement, indices are counted from $0$, as for a tree of coverings: the node $(h, i)$ of this page is
the node $(h, i - 1)$ there.

## Proof

The nodes $(g, j)$ with $P_{g,j} \subseteq P_{h,i}$ include $(h, i)$ and, with each node $(g, j)$, its two children, as
$P_{g,j} = P_{g+1, 2j-1} \cup P_{g+1, 2j}$. So they include every descendant of $(h, i)$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, conditions (1) and (2) and the set of descendants
  of a node, and Appendix A.1, proof of Theorem 6, third step, which uses this inclusion ("by definition of a tree of
  coverings, the domains of the descendants of these nodes are still included") without stating it as a lemma.
