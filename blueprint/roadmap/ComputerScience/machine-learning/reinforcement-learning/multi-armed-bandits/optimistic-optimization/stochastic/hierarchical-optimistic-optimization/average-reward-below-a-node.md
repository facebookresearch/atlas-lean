# Average reward below a node

Let $(H_t, I_t)$, $t \ge 1$, be a sequence of nodes $(h, i)$, $h \ge 0$ and $1 \le i \le 2^h$, of the infinite binary
tree, whose nodes are those of every [tree of coverings](../trees-of-coverings/tree-of-coverings.md), and
$Y_t \in \mathbb R$, $t \ge 1$, a sequence of rewards. For a node $(h, i)$ and $n \ge 0$ such that the
[number of plays below](number-of-plays-below-a-node.md) $(h, i)$ up to round $n$ satisfies $T_{h,i}(n) \ge 1$, the
*average reward below* $(h, i)$ up to round $n$ is

$$
\hat\mu_{h,i}(n) = \frac{1}{T_{h,i}(n)} \sum_{t \in R} Y_t,
$$

where $R$ is the set of rounds $t$ with $1 \le t \le n$ whose node $(H_t, I_t)$ is a
[descendant](../trees-of-coverings/descendants-of-a-node.md) of $(h, i)$. When $T_{h,i}(n) = 0$, the same formula, with
an empty sum and the convention $x / 0 = 0$, gives $\hat\mu_{h,i}(n) = 0$.

## Remarks

The [U-value](u-value-of-a-node.md) never uses the value $0$ at $T_{h,i}(n) = 0$, where the source leaves
$\hat\mu_{h,i}(n)$ undefined. The source takes the rewards in $[0, 1]$, a special case. The average depends only on the
nodes and the rewards of the rounds $1, \dots, n$. In the formal statement, these are given as finite sequences, and
rounds and indices are counted from $0$: the coordinate $t$ of the sequences holds the node $(H_{t+1}, I_{t+1})$ and the
reward $Y_{t+1}$, and the node $(h, i)$ is stored as $(h, i - 1)$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, the average $\hat\mu_{h,i}(n)$ of the rewards
  received in rounds when some descendant of $(h, i)$ was chosen.
