# The B-values do not decrease along the path of HOO

Let $\nu_1$ and $\rho$ be real numbers and fix a tie-breaking rule for each round. In every round $n \ge 1$ of
[HOO](hoo.md), whatever the real rewards of the earlier rounds, let $(g, j)$ be a node of $\mathcal T_{n-1}$ and let
$(g + 1, j')$ be the child to which HOO moves from $(g, j)$: the child of larger B-value $B_{\cdot}(n - 1)$, the
tie-breaking rule of round $n$ choosing between two children of equal B-value. Then their
[B-values](b-value-of-a-node.md) satisfy $B_{g,j}(n - 1) \le B_{g+1,j'}(n - 1)$. In particular, the B-values do not
decrease along the path that HOO follows from the root in round $n$.

## Remarks

The nodes and the B-values depend only on $\nu_1$, $\rho$, the tie-breaking rules and the rewards of the earlier rounds,
not on the tree of coverings, the points or the point kernels, so the statement holds in particular for HOO on a
[tree of coverings](../trees-of-coverings/tree-of-coverings.md) whose regions are all nonempty, with $\nu_1 > 0$,
$0 < \rho < 1$, any point kernels and rewards in $[0, 1]$, the source's setting, and, as it holds for all tie-breaking
rules, for every outcome of the coins with which the source breaks ties. In the formal statement, the rewards of the
first $n - 1$ rounds are a finite real sequence, and rounds are counted from $0$.

## Proof

As $(g, j) \in \mathcal T_{n-1}$, $B_{g,j}(n - 1)$ is the minimum of $U_{g,j}(n - 1)$ and of the larger of the B-values
of the two children of $(g, j)$, and $(g + 1, j')$ is a child of larger B-value.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Appendix A.1, proof of Lemma 14, p. 1678 ("by definition,
  B-values can only increase on a chosen path").
