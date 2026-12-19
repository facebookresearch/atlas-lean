# Every feasible deterministic ski-rental strategy has the cost of a rent-then-buy threshold

Let $B \in \mathbb{N}$ be the purchase price, and view ski rental as an [online problem](../ski-rental-competitive/ski-problem.md) with one unit request per day, whose answer records whether the skis are bought that day, and whose feasible runs buy at most once. For every [deterministic online strategy](../competitive-framework/strategy.md) $A$ for this problem that is [feasible](../competitive-framework/strategy-feasible.md), there is one [ski-rental strategy](../ski-rental-problem/strategy.md) $s$, buying on a fixed day $t \in \mathbb{N}$ or never, such that for every request sequence $\sigma$ the [cost of $A$ on $\sigma$](../competitive-framework/alg-cost.md) equals the [ski-rental cost](../ski-rental-problem/cost.md) of $s$ for a season of $n = |\sigma|$ days: $(t - 1) + B$ if $s$ buys on a day $t$ with $1 \le t \le n$, and $n$ otherwise. The zero-day season is allowed, and the option $t=0$ has the same cost as never buying. The same $s$ serves every request sequence.

## Sources

- A. R. Karlin, M. S. Manasse, L. Rudolph and D. D. Sleator, "Competitive Snoopy Caching", Algorithmica 3, 1988.
- A. Borodin and R. El-Yaniv, "Online Computation and Competitive Analysis", Cambridge University Press, 1998, Section 1.1 (ski rental); the cost-equivalence statement for the online-strategy representation above is derived here.
