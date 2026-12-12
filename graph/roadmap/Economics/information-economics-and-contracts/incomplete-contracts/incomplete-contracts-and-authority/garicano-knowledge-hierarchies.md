# Garicano knowledge hierarchies

When learning is costly and asking for help takes the helper's time, the optimal organization assigns the most common problems to production workers and the rare ones to managers who solve the exceptions, with a span of control set by communication cost.

**Setting.** Problems are indexed by $z\ge0$ with distribution $F$ and strictly decreasing density $f>0$, so lower $z$ are more common. Each production worker draws one problem per unit time and can solve it if $z$ lies in its knowledge set; acquiring knowledge of a set of measure $\ell$ costs $c\ell$, $c>0$. A team has one manager and $n$ workers; each unsolved problem is passed to the manager, absorbing $h\in(0,1)$ of the manager's unit time. The team maximizes problems solved net of learning costs, per member.

**Theorem (Garicano 2000).** In an optimal two-layer team, workers know an interval $[0,z_p]$ and the manager knows $[z_p,z_p+z_m]$, disjoint from workers' knowledge (management by exception), and feasibility requires

$$
nh(1-F(z_p))\le 1.
$$

If span is a divisible choice and the team value at fixed cutoffs strictly increases with span until capacity is reached, then the constraint binds and $n=1/[h(1-F(z_p))]$. For integer span use the corresponding integer capacity constraint.

## Expansion

- An exchange argument shows that learning more common problems first is optimal because $f$ is decreasing.
- Overlap between manager and worker knowledge wastes learning cost, since the manager sees only problems workers fail.
- Optimality of the span follows from the manager's time constraint, which must bind, and $1-F(z_p)>0$ for finite $z_p$.

## Depends on

- [Allocation of decision authority](authority-allocation-game.md)

## Proof depends on

None.

## Sources

- [Garicano (2000), Hierarchies and the Organization of Knowledge in Production, Journal of Political Economy 108, 874–904](https://doi.org/10.1086/317671)
