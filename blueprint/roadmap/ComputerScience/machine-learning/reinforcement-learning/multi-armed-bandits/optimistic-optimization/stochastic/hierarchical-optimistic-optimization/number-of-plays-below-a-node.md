# Number of plays below a node

Let $(H_t, I_t)$, $t \ge 1$, be a sequence of nodes $(h, i)$, $h \ge 0$ and $1 \le i \le 2^h$, of the infinite binary
tree of a [tree of coverings](../trees-of-coverings/tree-of-coverings.md), the nodes played in the rounds
$t = 1, 2, \dots$. For a node $(h, i)$ and $n \ge 0$, the *number of plays below* $(h, i)$ up to round $n$,
$T_{h,i}(n)$, is the number of rounds $t$ with $1 \le t \le n$ whose node $(H_t, I_t)$ is a
[descendant](../trees-of-coverings/descendants-of-a-node.md) of $(h, i)$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, the number $T_{h,i}(n)$ of times a descendant of
  $(h, i)$ is played up to and including round $n$.

## Depends on

- [Tree of coverings](../trees-of-coverings/tree-of-coverings.md)
- [Descendants of a node in a tree of coverings](../trees-of-coverings/descendants-of-a-node.md)
- [Cardinality of a finite set](../../../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
