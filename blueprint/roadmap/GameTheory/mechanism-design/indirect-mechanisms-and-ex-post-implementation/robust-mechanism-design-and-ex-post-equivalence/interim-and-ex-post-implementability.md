# Interim and ex post implementability

Fix a [payoff environment](payoff-environments-and-social-choice-correspondences.md) and a [type space](type-spaces-with-known-payoff-types.md) $\mathcal T$. A *direct mechanism* on $\mathcal T$ is a function $f : T \to Y$. It is *interim incentive compatible* if, for all $i$, $t \in T$ and $t'_i \in T_i$,

$$
\int_{T_{-i}} u_i\big(f(t_i, t_{-i}), \hat\theta(t_i, t_{-i})\big)\,d\hat\pi_i(t_i) \ge \int_{T_{-i}} u_i\big(f(t'_i, t_{-i}), \hat\theta(t_i, t_{-i})\big)\,d\hat\pi_i(t_i),
$$

for direct mechanisms for which these integrals are defined (on a finite type space they are sums). It *achieves* $F$ if $f(t) \in F(\hat\theta(t))$ for all $t$, and $F$ is *interim implementable on* $\mathcal T$ if some interim incentive compatible direct mechanism on $\mathcal T$ achieves $F$.

A direct mechanism $f : \Theta \to Y$ is *ex post incentive compatible* if $u_i(f(\theta), \theta) \ge u_i(f(\theta'_i, \theta_{-i}), \theta)$ for all $i$, $\theta \in \Theta$ and $\theta'_i \in \Theta_i$, and *dominant strategies incentive compatible* if $u_i(f(\theta_i, \theta'_{-i}), \theta) \ge u_i(f(\theta'), \theta)$ for all $i$, $\theta$ and $\theta'$. The social choice correspondence $F$ is *ex post implementable* if some ex post incentive compatible $f : \Theta \to Y$ has $f(\theta) \in F(\theta)$ for all $\theta$. When each $u_i$ depends on $\theta$ only through $\theta_i$, ex post and dominant strategies incentive compatibility coincide.

## Depends on

- [Payoff environments and social choice correspondences](payoff-environments-and-social-choice-correspondences.md)
- [Type spaces with known payoff types](type-spaces-with-known-payoff-types.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Mechanism Design", Econometrica 73(6) (2005), 1771–1813, doi:10.1111/j.1468-0262.2005.00638.x, Section 2.3, Definitions 1–6 (pp. 1777–1778).
