# Growth-optimal constant allocation of the self-replicator model

Over all constant allocations, the growth rate of the self-replicator model at a steady state with positive growth is bounded by an explicit maximal value, and that value is attained at a steady state with an explicit allocation.

**Setting.** Use the [self-replicator model of dynamic resource allocation](self-replicator-model-of-dynamic-resource-allocation.md), with constants $E_M>0$ and $K>0$ and state space $\Omega=(0,\infty)\times(0,1)$. For a constant control $\alpha\in(0,1)$, a steady state at allocation $\alpha$ is a point $(p,r)\in\Omega$ at which both right-hand sides of the model vanish, and its growth rate is $\frac{p}{K+p}\,r$. Let

$$
\alpha^*_{\mathrm{opt}}=\frac{E_M+\sqrt{KE_M}}{E_M+2\sqrt{KE_M}+1},\qquad \mu^*_{\mathrm{opt}}=\frac{E_M}{E_M+2\sqrt{KE_M}+1}.
$$

**Statement.**

1. For every $\alpha\in(0,1)$ and every steady state $(p,r)\in\Omega$ at allocation $\alpha$ with positive growth rate, $\frac{p}{K+p}\,r\le\mu^*_{\mathrm{opt}}$.
2. There is a steady state $(p,r)\in\Omega$ at allocation $\alpha^*_{\mathrm{opt}}$ whose growth rate equals $\mu^*_{\mathrm{opt}}$.

## Depends on

- [Self-replicator model of dynamic resource allocation](self-replicator-model-of-dynamic-resource-allocation.md)

## Proof depends on

- [Steady states of the self-replicator model at constant allocation](steady-states-of-the-self-replicator-model-at-constant-allocation.md)

## Remarks

*Route in the source.* The source writes the steady-state values $r^*$ and $\mu^*$ as functions of $p^*$ by evaluating $dp/dt=0$, sets $\partial\mu^*/\partial p^*=0$ to determine the maximum growth rate at steady state and the optimal resource allocation bringing it about, and refers to its first supporting text for the computation.

*Form in the precursor level.* The source also writes the optimum in terms of the optimal precursor level $p^*_{\mathrm{opt}}$ as $\alpha^*_{\mathrm{opt}}=p^*_{\mathrm{opt}}\big/\bigl(p^*_{\mathrm{opt}}+\frac{K}{K+p^*_{\mathrm{opt}}}(1+p^*_{\mathrm{opt}})\bigr)$ and $\mu^*_{\mathrm{opt}}=p^{*2}_{\mathrm{opt}}/(p^{*2}_{\mathrm{opt}}+2Kp^*_{\mathrm{opt}}+K)$ (its Eq. (23)).

*Terminology.* The source calls the steady state at $\alpha^*_{\mathrm{opt}}$ the optimal steady state, the steady state leading to the optimal growth rate; this page calls it the growth-optimal steady state. It also reports, from a plot of the steady-state growth rate against $\alpha$ at specific parameter values, that the maximal growth rate is attained for a unique $\alpha$; uniqueness is not part of this page, nor is stability.

## Sources

- N. Giordano, F. Mairet, J.-L. Gouzé, J. Geiselmann and H. de Jong, *Dynamical allocation of cellular resources as an optimal control problem: novel insights into microbial growth strategies*, PLOS Computational Biology 12 (2016) e1004802, <https://doi.org/10.1371/journal.pcbi.1004802>, published open-access version (PubMed Central PMC4784908): Results, "Growth-rate maximization of the self-replicator reproduces bacterial growth laws" (the steady-state growth rate as a function of the allocation $\alpha$, maximal at $\alpha^*_{\mathrm{opt}}$); Methods, "Steady-state analysis of model", the paragraph before Eq. (22) ("the maximum growth rate at steady state" and "the optimal resource allocation bringing about this maximal growth rate"), Eq. (22) and Eq. (23).
