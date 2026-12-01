# The B-values do not decrease along the path of HOO

Let $(P_{h,i})$ be a [tree of coverings](../trees-of-coverings/tree-of-coverings.md) of a measurable space $\mathcal X$
whose regions are all nonempty, and consider [HOO](hoo.md) with parameters $\nu_1 > 0$ and $0 < \rho < 1$, any
tie-breaking rule and any point kernels. In every round $n \ge 1$, if $(g, j)$ is a node of $\mathcal T_{n-1}$ on the
path that HOO follows from the root and $(g + 1, j')$ is the next node on that path, then their
[B-values](b-value-of-a-node.md) satisfy $B_{g,j}(n - 1) \le B_{g+1,j'}(n - 1)$.

## Proof

As $(g, j) \in \mathcal T_{n-1}$, $B_{g,j}(n - 1)$ is the minimum of $U_{g,j}(n - 1)$ and of the larger of the B-values
of the two children of $(g, j)$, and $(g + 1, j')$ is a child of larger B-value.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Appendix A.1, proof of Lemma 14 ("by definition, B-values can
  only increase on a chosen path").

## Depends on

- [Tree of coverings](../trees-of-coverings/tree-of-coverings.md)
- [Hierarchical optimistic optimization (HOO)](hoo.md)
- [B-value of a node](b-value-of-a-node.md)
