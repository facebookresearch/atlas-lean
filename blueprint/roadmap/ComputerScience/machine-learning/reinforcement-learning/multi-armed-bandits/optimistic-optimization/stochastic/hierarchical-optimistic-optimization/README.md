# Hierarchical optimistic optimization

HOO plays one node of a tree of coverings per round, following from the root the children of larger B-value, computed
from the numbers of plays and the average rewards below the nodes.

- [Hierarchical optimistic optimization (HOO)](hoo.md)
- [Number of plays below a node](number-of-plays-below-a-node.md)
- [Average reward below a node](average-reward-below-a-node.md)
- [U-value of a node](u-value-of-a-node.md)
- [B-value of a node](b-value-of-a-node.md)
- [HOO is a strategy](hoo-is-a-strategy.md)
- [Each node is played at most once by HOO](each-node-is-played-at-most-once-by-hoo.md)
- [The tree of HOO contains the parent of each of its nodes](parents-of-the-nodes-played-by-hoo.md)
- [The B-values do not decrease along the path of HOO](b-values-along-the-path-of-hoo.md)

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3.
