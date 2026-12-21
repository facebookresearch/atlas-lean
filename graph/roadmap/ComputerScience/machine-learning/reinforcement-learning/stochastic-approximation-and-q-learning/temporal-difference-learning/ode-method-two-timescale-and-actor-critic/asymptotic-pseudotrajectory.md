# Asymptotic pseudotrajectory of a semiflow

Let $(M,d)$ be a metric space. A semiflow on $M$ is a continuous map
$\Phi:[0,\infty)\times M\to M$ with $\Phi_0(x)=x$ and
$\Phi_{s+t}(x)=\Phi_s(\Phi_t(x))$, where $\Phi_t(x)=\Phi(t,x)$.
For a flow the same conditions hold with time in $\mathbb R$.

A continuous path $X:[0,\infty)\to M$ is an **asymptotic pseudotrajectory** of
$\Phi$ if, for every $T>0$,

$$
\lim_{t\to\infty}\sup_{0\le h\le T}d\bigl(X(t+h),\Phi_h(X(t))\bigr)=0.
$$

The path is called precompact if the closure of its image in $M$ is compact.

## Depends on

- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

None.

## Sources

- Michel Benaïm, [*Dynamics of stochastic approximation algorithms*](https://www.numdam.org/item/SPS_1999__33__1_0.pdf), Séminaire de Probabilités (Strasbourg) 33 (1999), §3, p. 9 (semiflows, flows, asymptotic pseudotrajectories and precompactness).
