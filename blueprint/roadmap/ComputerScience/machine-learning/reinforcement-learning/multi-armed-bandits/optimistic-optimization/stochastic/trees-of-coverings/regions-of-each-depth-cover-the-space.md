# The regions of each depth cover the space

Let $(P_{h,i})$ be a [tree of coverings](tree-of-coverings.md) of a measurable space $\mathcal X$. For every depth
$h \ge 0$, $P_{h,1} \cup \dots \cup P_{h,2^h} = \mathcal X$.

In the formal statement, indices are counted from $0$: the regions of depth $h$ are indexed by $0, \dots, 2^h - 1$
there, and $P_{h,i}$ is the region of index $i - 1$.

## Proof

By induction on $h$: $P_{0,1} = \mathcal X$, and the indices of depth $h + 1$ are the numbers $2i - 1$ and $2i$ for
$1 \le i \le 2^h$, so the union of the regions of depth $h + 1$ is the union over $i$ of
$P_{h+1, 2i-1} \cup P_{h+1, 2i} = P_{h,i}$, which is $\mathcal X$ by the induction hypothesis.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, the corollary of conditions (1) and (2) that the
  regions of each depth cover $\mathcal X$.
