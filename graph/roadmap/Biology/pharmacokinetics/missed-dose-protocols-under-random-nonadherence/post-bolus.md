# Post Bolus

For per-interval survival fraction $\alpha$, dose size $D$, bioavailability $F$ and distribution
volume $V$, the concentration just after dose `N`:
$c_0 \alpha^N + \frac{DF}{V} \sum_{j=0}^{N} \alpha^{N-j} \operatorname{dose}(q, \xi, j)$, where the
deterministic `c₀` is the concentration immediately before the dose at time zero and
$\operatorname{dose}(q, \xi, j)$ is the amount protocol `q` gives at time `j` under the adherence
record `ξ`; the sum includes both doses zero and `N`.
