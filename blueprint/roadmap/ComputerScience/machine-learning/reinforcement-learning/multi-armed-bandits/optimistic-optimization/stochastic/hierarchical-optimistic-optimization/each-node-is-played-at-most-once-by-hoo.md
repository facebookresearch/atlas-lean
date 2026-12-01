# Each node is played at most once by HOO

Let $(P_{h,i})$ be a [tree of coverings](../trees-of-coverings/tree-of-coverings.md) of a measurable space $\mathcal X$
whose regions are all nonempty, and consider [HOO](hoo.md) with parameters $\nu_1 > 0$ and $0 < \rho < 1$, any
tie-breaking rule and any point kernels. Whatever the rewards, the nodes $(H_n, I_n)$, $n \ge 1$, that HOO plays are
pairwise distinct.

## Proof

For $m < n$, the node $(H_m, I_m)$ belongs to $\mathcal T_{n-1}$, while the node $(H_n, I_n)$ played in round $n$ does
not.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Appendix A.1, proof of Theorem 6, third step, p. 1683 ("From
  the definition of the algorithm, each node is played at most once").

## Depends on

- [Tree of coverings](../trees-of-coverings/tree-of-coverings.md)
- [Hierarchical optimistic optimization (HOO)](hoo.md)
