# Stokey optimality of constant price

Stokey shows that a durable-goods monopolist who can commit to a price path, faces constant costs and buyers who discount the future at its own rate, gains nothing from intertemporal price discrimination: selling once at the static monopoly price is optimal.

**Setting.** Take the durable-goods monopoly model with selling and commitment, infinite horizon, a common discount factor $\delta\in(0,1)$, constant unit cost $c_t=c\ge 0$, and buyer types $w$ with distribution $G$. Write $v=w/(1-\delta)$ for a buyer's value of owning from now on, and let $p^m$ maximize the static profit $(p-c)\,\Pr(v\ge p)$, assumed to exist.

**Theorem (Stokey 1979).** Among all committed price paths, it is optimal to charge $p_0=p^m$ and never sell later at a lower price; the optimal profit equals the static monopoly profit $(p^m-c)\Pr(v\ge p^m)$. Hence intertemporal price discrimination is not profitable.

## Expansion

- Any path of nonnegative posted prices, with never buying allowed and a utility-maximising rule for ties, induces purchase dates $\tau(v)$ that are nonincreasing in $v$, and incentive compatibility pins down the present value of payments as a function of the allocation.
- View the purchase date as an effective allocation $a(v)=\delta^{\tau(v)}\in[0,1]$, with $a(v)=0$ for a nonbuyer. The incentive-compatible allocation is nondecreasing, and the present-value payment satisfies the one-dimensional envelope identity. Express $a$ as a mixture of threshold allocations and use the same mixture for payments and costs (with no-sale mass if necessary).
- Every threshold component earns at most the static monopoly profit: one that sells to all $v\ge p$ is the static posted price $p$, and one that sells only to $v>p$ earns the limit of what posted prices above $p$ earn as they fall to $p$. This proves the upper bound without a density or monotone virtual values; ties at a posted price can be resolved in favor of trade.
- This allocation is implemented by a constant price $p^m$, which is the static optimum.

## Depends on

- [Durable-goods monopoly model](durable-goods-monopoly-model.md)

## Proof depends on

- [Durable-goods monopoly model](durable-goods-monopoly-model.md)

## Sources

- [Stokey (1979), Intertemporal Price Discrimination, Quarterly Journal of Economics 93](https://doi.org/10.2307/1883163)
