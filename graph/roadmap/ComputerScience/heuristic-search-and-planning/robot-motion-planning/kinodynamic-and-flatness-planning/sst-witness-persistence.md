# Persistence of an SST witness representative near a covering center

Let $z$ be a center in a covering-ball sequence of radius $\delta>0$. In an SST tree with pruning radius $\delta_s>0$, take a selection radius $\delta_{\mathrm{BN}}>0$ such that $\delta_{\mathrm{BN}}+2\delta_s<\delta$, and write $\delta_c=\delta-\delta_{\mathrm{BN}}-2\delta_s$. Suppose a vertex $v$ becomes active at iteration $n$ and its state lies in $B_{\delta_c}(z)$. At the end of every iteration $m\ge n$, the witness assigned to $v$ at its admission has an active representative whose state lies in $B_{\delta-\delta_{\mathrm{BN}}}(z)$ and whose cost is at most $c(v)$.

## Depends on

- [Equal-cost covering balls along a trajectory](kinodynamic-covering-balls.md)
- [SST witness representative update](sst-witness-representative-rule.md)

## Proof depends on

None.

## Sources

- Y. Li, Z. Littlefield, and K. E. Bekris, "Asymptotically Optimal Sampling-Based Kinodynamic Planning", International Journal of Robotics Research 35(5) (2016), 528–564, doi:10.1177/0278364915614386, arXiv:1407.2896v5, Proposition 13 and Section 5.4, Lemma 27.
