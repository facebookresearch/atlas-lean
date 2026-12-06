# A binary hierarchical partition with measurable cells is a tree of coverings

Let $(\mathcal X, \mathcal A)$ be a measurable space and $(X_{h,i}, x_{h,i})$ a
[hierarchical partition](../../hierarchical-partition.md) of $\mathcal X$ with branching factor $2$ whose cells are
measurable. Then the sets $P_{h,i} = X_{h, i-1}$, for $h \ge 0$ and $1 \le i \le 2^h$, form a
[tree of coverings](tree-of-coverings.md) of $\mathcal X$.

In the formal statement, the tree's indices are counted from $0$, like those of the partition, so the region of index
$i$ of the tree is the cell $X_{h,i}$ for $0 \le i \le 2^h - 1$.

## Proof

$P_{0,1} = X_{0,0} = \mathcal X$. The nodes $(h + 1, 2i - 1)$ and $(h + 1, 2i)$ of the tree correspond to the children
$(h + 1, 2(i - 1))$ and $(h + 1, 2(i - 1) + 1)$ of the node $(h, i - 1)$ of the partition, whose cells have union
$X_{h, i-1} = P_{h,i}$.

The statement is a direct re-indexing of the two definitions, not a result printed in either source.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, conditions (1) and (2).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.2.1.
