# Number of plays below a node

Let $(H_t, I_t)$, $t \ge 1$, be a sequence of nodes $(h, i)$, $h \ge 0$ and $1 \le i \le 2^h$, of the infinite binary
tree, whose nodes are those of every [tree of coverings](../trees-of-coverings/tree-of-coverings.md), the nodes played
in the rounds $t = 1, 2, \dots$. For a node $(h, i)$ and $n \ge 0$, the *number of plays below* $(h, i)$ up to round
$n$, $T_{h,i}(n)$, is the number of rounds $t$ with $1 \le t \le n$ whose node $(H_t, I_t)$ is a
[descendant](../trees-of-coverings/descendants-of-a-node.md) of $(h, i)$.

## Remarks

The number $T_{h,i}(n)$ depends only on the nodes of the rounds $1, \dots, n$. In the formal statement, these nodes are
given as a finite sequence, and rounds and indices are counted from $0$: the coordinate $t$ of the sequence holds the
node $(H_{t+1}, I_{t+1})$, and the node $(h, i)$ is stored as $(h, i - 1)$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, the number $T_{h,i}(n)$ of times a descendant of
  $(h, i)$ is played up to and including round $n$.
