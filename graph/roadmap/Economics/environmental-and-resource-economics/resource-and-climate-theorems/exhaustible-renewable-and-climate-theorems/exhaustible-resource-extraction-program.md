# Exhaustible resource extraction program

An exhaustible resource program chooses a nonnegative extraction path from a finite stock to maximize discounted net value; along interior paths with constant unit cost the net price rises at the rate of interest, which is Hotelling's rule.

**Setting.** The initial stock is $S_0>0$, the discount rate is $r>0$, and extraction $q:[0,\infty)\to\mathbb{R}_{+}$ is measurable. The remaining stock is $S_t=S_0-\int_0^t q_\tau\,d\tau$, and feasibility requires $S_t\ge0$ for all $t$, equivalently

$$
\int_0^\infty q_t\,dt\le S_0.
$$

Extraction cost $C(q,S)$ is convex in $q$ and nonincreasing in $S$, with $C(0,S)=0$.

**Definition (Extraction programs).** A competitive owner facing prices $p_t$ maximizes

$$
\int_0^\infty e^{-rt}\left[p_tq_t-C(q_t,S_t)\right]dt
$$

over feasible paths. A planner with inverse demand $P$ maximizes $\int_0^\infty e^{-rt}\left[\int_0^{q_t}P(y)\,dy-C(q_t,S_t)\right]dt$. The current-value shadow price of the stock is $\lambda_t$.

**Convention (Hotelling rule).** When $C(q,S)=cq$ with $c\ge0$, an optimal price-taking extraction path with finite stock multiplier $\lambda_0$ satisfies $e^{-rt}(p_t-c)\le\lambda_0$ almost everywhere, with equality almost everywhere on $\{t:q_t>0\}$. Here $\lambda_0\ge0$ and $\lambda_0(S_0-\int_0^\infty q_t\,dt)=0$. On a positive-extraction interval with continuous prices, this gives $p_t-c=(p_s-c)e^{r(t-s)}$ for $s,t$ in that interval.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Current-value Hamiltonian](../../climate-economy-models/current-value-hamiltonian.md), an example from a different model, one of climate and economy

## Sources

- [Hotelling (1931), The Economics of Exhaustible Resources, Journal of Political Economy 39, 137-175](https://doi.org/10.1086/254195)
