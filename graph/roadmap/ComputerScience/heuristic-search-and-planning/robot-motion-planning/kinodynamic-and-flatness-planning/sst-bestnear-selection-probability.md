# Positive local selection probability for SST BestNear

Consider an SST tree with the witness representative update and a covering-ball center $z$ of radius $\delta>0$. Let $\delta_s,\delta_{\mathrm{BN}}>0$ and $\delta_c=\delta-\delta_{\mathrm{BN}}-2\delta_s>0$. In the Euclidean-ball setting of the selection argument, assume that the sampling domain $X\subseteq\mathbb R^d$ is Lebesgue measurable with finite positive $d$-dimensional measure and contains the full closed Euclidean ball of radius $\delta$ about $z$. At each iteration, conditional on the past, BestNear samples a state uniformly from $X$. It selects a least-cost active vertex within distance $\delta_{\mathrm{BN}}$ of the sample if one exists, and otherwise a nearest active vertex, breaking ties arbitrarily. If a vertex with state in $B_{\delta_c}(z)$ becomes active at iteration $n$, there is a constant $\gamma>0$, independent of later iterations and tree histories, such that at each iteration $m>n$ the conditional probability of selecting a vertex with state in $B_\delta(z)$ is at least $\gamma$.

## Depends on

- [Equal-cost covering balls along a trajectory](kinodynamic-covering-balls.md)
- [SST witness representative update](sst-witness-representative-rule.md)

## Proof depends on

- [Persistence of an SST witness representative near a covering center](sst-witness-persistence.md)

## Sources

- Y. Li, Z. Littlefield, and K. E. Bekris, "Asymptotically Optimal Sampling-Based Kinodynamic Planning", International Journal of Robotics Research 35(5) (2016), 528–564, doi:10.1177/0278364915614386, arXiv:1407.2896v5, Algorithm 6 and Section 5.4, Lemma 28.
