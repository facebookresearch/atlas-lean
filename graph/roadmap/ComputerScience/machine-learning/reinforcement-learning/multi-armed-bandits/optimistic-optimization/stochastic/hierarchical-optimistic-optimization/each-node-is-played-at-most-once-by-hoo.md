# Each node is played at most once by HOO

Let $\nu_1$ and $\rho$ be real numbers and fix a tie-breaking rule for each round. Whatever the real rewards
$Y_1, Y_2, \dots$, the nodes $(H_n, I_n)$, $n \ge 1$, that [HOO](hoo.md) plays with these parameters, these rules and
these rewards are pairwise distinct.

## Remarks

The nodes that HOO plays depend only on $\nu_1$, $\rho$, the tie-breaking rules and the rewards of the earlier rounds,
not on the tree of coverings, the points or the point kernels. So the statement holds in particular for HOO on a
[tree of coverings](../trees-of-coverings/tree-of-coverings.md) whose regions are all nonempty, with $\nu_1 > 0$,
$0 < \rho < 1$, any point kernels and rewards in $[0, 1]$, the source's setting, and, as it holds for all tie-breaking
rules, for every outcome of the coins with which the source breaks ties. In the formal statement, the rewards are an
infinite real sequence, and rounds are counted from $0$.

## Proof

For $m < n$, the node $(H_m, I_m)$ belongs to $\mathcal T_{n-1}$, while the node $(H_n, I_n)$ played in round $n$ does
not.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Appendix A.1, proof of Theorem 6, third step, p. 1683 ("From
  the definition of the algorithm, each node is played at most once").
