# Knuth's interval recurrence gives the least weighted search cost of a binary search tree

**Knuth's interval recurrence gives the least weighted search cost of a binary search
tree.** Let $R$ be a linearly ordered cancellative additive commutative monoid, let $n$ be a
natural number, and let $p, q : \mathbb{N} \to R$, of which only the key weights
$p_1, \dots, p_n$ and the gap weights $q_0, \dots, q_n$ are used. Let $c$ be the interval
recurrence with Knuth's weight $w(i, j) = \sum_{i < k \le j} p_k + \sum_{i \le g \le j} q_g$:
$c(i, i) = 0$ and $c(i, j) = w(i, j) + \min_{i < k \le j} \big(c(i, k - 1) + c(k, j)\big)$ for
$i < j$.
Consider the binary trees whose nodes are labelled by $0, \dots, n - 1$ and whose inorder
traversal is $0, 1, \dots, n - 1$: binary search trees on the keys $1, \dots, n$, the node
labelled $k - 1$ holding the key $k$. Such a tree has $n + 1$ empty subtrees. With the root at
depth $0$, the weighted search cost of such a tree is

$$\sum_{k=1}^{n} (d_k + 1)\, p_k + \sum_{g=0}^{n} \ell_g\, q_g,$$

where $d_k$ is the depth of the node holding the key $k$, $\ell_g$ is the depth of the $g$-th
empty subtree from the left (counting from $0$), and $m\, x$ is the $m$-fold sum of $x$ in $R$.
Then $c(0, n)$ is the least weighted search cost of such a tree: some such tree has weighted
search cost $c(0, n)$, and every such tree has weighted search cost at least $c(0, n)$.

## Sources

- D. E. Knuth, "Optimum Binary Search Trees", Acta Informatica 1 (1971).
- F. F. Yao, "Efficient Dynamic Programming Using Quadrangle Inequalities", STOC 1980.
