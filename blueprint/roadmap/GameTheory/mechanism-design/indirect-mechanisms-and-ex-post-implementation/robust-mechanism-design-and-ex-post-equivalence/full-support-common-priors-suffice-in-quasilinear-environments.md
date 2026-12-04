# Full-support common priors suffice in quasilinear environments

In a quasilinear environment, which is [separable](separable-environments.md), if $F$ is [interim implementable](interim-and-ex-post-implementability.md) on every full support common prior payoff [type space](type-spaces-with-known-payoff-types.md), then $F$ is ex post implementable.

## Proof sketch

Write the gain from misreporting and the margin of a transfer rule $f_i : \Theta_i \to \mathbb{R}$ at fixed $\theta_{-i}$ as

$$
\delta_i(\theta'_i \mid \theta_i, \theta_{-i}) = v_i(f_0(\theta'_i, \theta_{-i}), \theta) - v_i(f_0(\theta), \theta), \qquad m(\theta_i, \theta'_i) = f_i(\theta_i) - f_i(\theta'_i) - \delta_i(\theta'_i \mid \theta_i, \theta_{-i}).
$$

The largest over transfer rules of the least margin is attained, since transfers can be restricted to a bounded set. If ex post implementation fails at some $j$ and $\theta_{-j}$, this maximum is some $-\eta < 0$, and for a full support prior under which every payoff type of $j$ assigns probability close to $1$ to $\theta_{-j}$ the interim constraints, which are linear in the transfers, have a negative margin too, a contradiction.

## Depends on

- [Separable environments](separable-environments.md)
- [Type spaces with known payoff types](type-spaces-with-known-payoff-types.md)
- [Interim and ex post implementability](interim-and-ex-post-implementability.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Mechanism Design", Econometrica 73(6) (2005), 1771–1813, doi:10.1111/j.1468-0262.2005.00638.x, Section 4.2, equation (17), Proposition 4 and its proof (pp. 1797–1799).
