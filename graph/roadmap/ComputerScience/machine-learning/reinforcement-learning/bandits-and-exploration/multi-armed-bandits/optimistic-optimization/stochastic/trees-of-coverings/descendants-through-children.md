# Descendants of a node through its children

Consider nodes $(h, i)$ of the infinite binary tree as on the page on
[descendants of a node](descendants-of-a-node.md): integers $h \ge 0$ and $1 \le i \le 2^h$, the children of $(h, i)$
being $(h + 1, 2i - 1)$ and $(h + 1, 2i)$. A node $(h', i')$ is a descendant of $(h, i)$ if and only if
$(h', i') = (h, i)$, or $(h', i')$ is a descendant of $(h + 1, 2i - 1)$, or $(h', i')$ is a descendant of
$(h + 1, 2i)$.

In the formal statement, indices are counted from $0$: the node $(h, i)$ of this page is the node $(h, i - 1)$ there,
whose children are $(h + 1, 2(i - 1))$ and $(h + 1, 2(i - 1) + 1)$.

## Proof

Let $D$ be the set of descendants of $(h, i)$ and $E$ the set of nodes that are $(h, i)$ or a descendant of one of its
children. Each child of $(h, i)$ is a descendant of $(h, i)$, and $D$ contains, with each of its nodes, the children of
that node, so $D$ contains the descendants of both children: $E \subseteq D$. Conversely, $E$ contains $(h, i)$, and it
contains the children of each of its nodes: the children of $(h, i)$ are descendants of themselves, and the children of
a descendant of a child of $(h, i)$ are again descendants of that child. As $D$ is the smallest such set,
$D \subseteq E$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, p. 1661, the recursive definition
  $\mathcal C(h, i) = \{(h, i)\} \cup \mathcal C(h + 1, 2i - 1) \cup \mathcal C(h + 1, 2i)$ of the set of descendants
  of a node. This page states that recursion for the descendants defined as the smallest child-closed set containing
  the node, which is the least solution of the recursion.
