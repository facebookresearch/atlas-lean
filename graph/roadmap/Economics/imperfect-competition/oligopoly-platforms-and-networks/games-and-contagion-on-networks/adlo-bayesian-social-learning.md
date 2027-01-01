# Acemoglu–Dahleh–Lobel–Ozdaglar Bayesian learning in social networks

When agents act once in sequence after observing a random subset of predecessors, unbounded private beliefs plus expanding observations yield asymptotic learning in every equilibrium, while expanding observations are necessary and bounded beliefs fail on key topologies.

**Setting.** A state $\theta\in\{0,1\}$ has equal prior probabilities. Agents $n=1,2,\dots$ act in order, choosing $x_n\in\{0,1\}$ and earning $1$ if $x_n=\theta$ and $0$ otherwise. Private signals are conditionally i.i.d. with mutually absolutely continuous laws $F_0,F_1$; the private belief is $p_n=\mathbb P(\theta=1\mid s_n)$ and its support has infimum $\beta$ and supremum $\bar\beta$. Beliefs are unbounded if $\beta=0$ and $\bar\beta=1$, bounded if $0<\beta$ and $\bar\beta<1$. Agent $n$ observes a random neighbourhood $B(n)\subseteq\{1,\dots,n-1\}$ drawn from $\mathbb Q_n$, the neighbourhoods being independent across agents and of $\theta$ and the signals, and the actions in $B(n)$. The network has expanding observations if for every $K$,

$$
\lim_{n\to\infty}\mathbb Q_n\Big(\max_{b\in B(n)}b<K\Big)=0,
$$

with the maximum of the empty set taken to be $0$. Asymptotic learning means $\lim_n\mathbb P(x_n=\theta)=1$.

**Theorem (Acemoglu, Dahleh, Lobel and Ozdaglar 2011).**

1. Without expanding observations, asymptotic learning fails in every equilibrium.
2. With unbounded private beliefs and expanding observations, asymptotic learning holds in every perfect Bayesian equilibrium.
3. With bounded private beliefs, asymptotic learning fails under full observation or if every agent observes at most one predecessor. It also fails if $|B(n)|$ is uniformly bounded and $\max B(n)\to\infty$ almost surely, and in the source's separate case of uniform independent sampling of a fixed number of predecessors.

## Expansion

- Show that each agent can at least match the decision of its most informative neighbour, giving an improvement principle along chains of observation.
- Under unbounded beliefs the improvement is strict whenever accuracy is below one, and expanding observations make chains arbitrarily long, so accuracy converges to one.
- Without expanding observations, a positive-probability set of agents relies on a bounded set of predecessors, bounding accuracy away from one; with bounded beliefs, herding cascades stop information aggregation on the listed topologies.

## Depends on

None.

## Proof depends on

None.

## Sources

- Acemoglu, D., Dahleh, M. A., Lobel, I. and Ozdaglar, A. (2011). Bayesian learning in social networks. Review of Economic Studies 78(4), 1201–1236. [doi:10.1093/restud/rdr004](https://doi.org/10.1093/restud/rdr004)
