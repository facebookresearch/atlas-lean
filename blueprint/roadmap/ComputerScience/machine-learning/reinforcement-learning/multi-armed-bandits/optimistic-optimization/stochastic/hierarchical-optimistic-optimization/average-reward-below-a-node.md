# Average reward below a node

Let $(H_t, I_t)$, $t \ge 1$, be a sequence of nodes $(h, i)$, $h \ge 0$ and $1 \le i \le 2^h$, of the infinite binary
tree of a [tree of coverings](../trees-of-coverings/tree-of-coverings.md), and $Y_t \in [0, 1]$, $t \ge 1$, a sequence
of rewards. For a node $(h, i)$ and $n \ge 0$ such that the [number of plays below](number-of-plays-below-a-node.md)
$(h, i)$ up to round $n$ satisfies $T_{h,i}(n) \ge 1$, the *average reward below* $(h, i)$ up to round $n$ is

$$
\hat\mu_{h,i}(n) = \frac{1}{T_{h,i}(n)} \sum_{t \in R} Y_t,
$$

where $R$ is the set of rounds $t$ with $1 \le t \le n$ whose node $(H_t, I_t)$ is a
[descendant](../trees-of-coverings/descendants-of-a-node.md) of $(h, i)$; it is not defined when $T_{h,i}(n) = 0$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, the average $\hat\mu_{h,i}(n)$ of the rewards
  received in rounds when some descendant of $(h, i)$ was chosen.

## Depends on

- [Tree of coverings](../trees-of-coverings/tree-of-coverings.md)
- [Descendants of a node in a tree of coverings](../trees-of-coverings/descendants-of-a-node.md)
- [Number of plays below a node](number-of-plays-below-a-node.md)
- [Sum over a finite set](../../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
