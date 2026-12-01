# Descendants of a node in a tree of coverings

Consider the infinite binary tree whose nodes are the pairs $(h, i)$ of integers with $h \ge 0$ and $1 \le i \le 2^h$,
with root $(0, 1)$, the children of $(h, i)$ being $(h + 1, 2i - 1)$ and $(h + 1, 2i)$, as in a
[tree of coverings](tree-of-coverings.md). The *descendants* of a node $(h, i)$ form the smallest set of nodes that
contains $(h, i)$ and, with each of its nodes, the two children of that node. The relation depends on the indices of
the nodes only, not on the regions of a tree.

In the formal statement, indices are counted from $0$, as for a tree of coverings: the node $(h, i)$ of this page is
the node $(h, i - 1)$ there, the root is $(0, 0)$, and the children of a node $(h, i)$ there are $(h + 1, 2i)$ and
$(h + 1, 2i + 1)$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, p. 1661, the set
  $\mathcal C(h, i) = \{(h, i)\} \cup \mathcal C(h + 1, 2i - 1) \cup \mathcal C(h + 1, 2i)$ of the descendants of a
  node, each node being a descendant of itself. Read as a definition, this recursion determines the descendants as its
  least solution, which is the smallest set described above.
