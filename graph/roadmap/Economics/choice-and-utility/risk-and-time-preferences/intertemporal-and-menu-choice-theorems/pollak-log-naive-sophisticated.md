# Pollak: naive and sophisticated paths coincide under log utility

In cake eating with an arbitrary discount function, logarithmic utility makes the naive planner and the sophisticated consistent planner consume the same share of remaining wealth at every date, so anticipating one's future selves changes nothing.

**Setting.** Dates are $t=0,1,\dots,T$ with $T<\infty$. Wealth $W_0>0$ evolves as $W_{t+1}=R(W_t-c_t)$ with $R>0$ and $0<c_t<W_t$ for $t<T$, and $c_T=W_T$. Self $t$ maximizes

$$
\sum_{k=0}^{T-t}D(k)\log c_{t+k},
$$

where $D(0)=1$ and $D(k)>0$ is otherwise arbitrary. A naive self $t$ consumes the first element of the plan optimal for $\sum_k D(k)\log c_{t+k}$; a sophisticated self plays the sophisticated consistent plan.

**Theorem (Pollak 1968).** The sophisticated consistent plan is unique, and both it and the naive path consume

$$
c_t=\frac{W_t}{\sum_{k=0}^{T-t}D(k)}\qquad(t=0,\dots,T).
$$

**Remark.** Naive: maximizing $\sum_k D(k)\log c_{t+k}$ subject to $\sum_k R^{-k}c_{t+k}=W_t$ gives $c_{t+k}\propto D(k)R^{k}$, so $c_t=W_t/\sum_k D(k)$. Sophisticated, by backward induction: if later selves consume fixed shares of wealth, self $t$'s continuation utility is $(\sum_{k\ge1}D(k))\log(W_t-c_t)$ plus a constant, so maximizing $\log c_t+(\sum_{k\ge1}D(k))\log(W_t-c_t)$ gives the same share.

## Depends on

- [Sophisticated consistent plan](sophisticated-consistent-plan.md)

## Proof depends on

- [Sophisticated consistent plan](sophisticated-consistent-plan.md)

## Sources

- [Pollak (1968), Consistent Planning, Review of Economic Studies 35](https://doi.org/10.2307/2296548)
