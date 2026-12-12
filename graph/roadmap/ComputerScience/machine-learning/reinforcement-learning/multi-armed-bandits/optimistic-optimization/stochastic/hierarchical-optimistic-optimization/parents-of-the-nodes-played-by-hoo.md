# The tree of HOO contains the parent of each of its nodes

Let $\nu_1$ and $\rho$ be real numbers and fix a tie-breaking rule for each round. Whatever the real rewards, for every
$n \ge 0$, every node of $\mathcal T_n = \{(0, 1)\} \cup \{(H_t, I_t) : 1 \le t \le n\}$, where $(H_t, I_t)$ is the node
that [HOO](hoo.md) plays in round $t$ with these parameters, these rules and these rewards, other than the root $(0, 1)$
has its parent in $\mathcal T_n$.

## Remarks

The nodes that HOO plays depend only on $\nu_1$, $\rho$, the tie-breaking rules and the rewards of the earlier rounds,
not on the tree of coverings, the points or the point kernels. So the statement holds in particular for HOO on a
[tree of coverings](../trees-of-coverings/tree-of-coverings.md) whose regions are all nonempty, with $\nu_1 > 0$,
$0 < \rho < 1$, any point kernels and rewards in $[0, 1]$, the source's setting, and, as it holds for all tie-breaking
rules, for every outcome of the coins with which the source breaks ties. In the formal statement, the rewards of the
rounds $1, \dots, n$ are a finite real sequence, and rounds and indices are counted from $0$, the root $(0, 1)$ being
stored as $(0, 0)$.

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
