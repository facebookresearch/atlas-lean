# Inventory balance with lost sales and a replenishment pipeline

Fix a deterministic lead time $L \in \mathbb{N}$. The initial deliveries $p_j$ for $0 \le j < L$,
orders $q_t$ and demands $D_t$ for periods $t \in \mathbb{N}$ are nonnegative real quantities.
In each period receive the scheduled delivery, place the order, then serve demand. At $L = 0$
the order arrives as soon as it is placed, before demand. The [receipt](receipt.md) is
$r_t = p_t$ for $t < L$ and $r_t = q_{t-L}$ otherwise. Just before receipt, the
[outstanding pipeline](pipeline-total.md) is $P_t = \sum_{0 \le j < L} r_{t+j}$, including
all deliveries still due at the horizon. It is zero when $L = 0$.

Write $I_t$ for opening stock and $w_t$ for the quantity deducted in period $t$. Use one of
the following rules throughout.

**Backlogging.** Initial [net stock](stock-trace.md) $I_0$ is any real number. Deduct the
full demand $w_t = D_t$, so $I_{t+1} = I_t + r_t - D_t$. [On-hand stock](on-hand.md) is
$\max(I_t,0)$ and [backlog](backlog.md) is $\max(-I_t,0)$.

**Lost sales.** Initial [stock](stock.md) $I_0$ is a nonnegative real number. Of the
[available stock](available.md) $a_t = I_t + r_t$, deduct only [sales](sales.md)
$w_t = \min(a_t,D_t)$. Carry $I_{t+1} = a_t - w_t$ into the next period and
[lose](lost-demand.md) the unmet demand $D_t - w_t$.

For either rule and every $T \in \mathbb{N}$, including $T = 0$, the cumulative stock balance
and the one-period change in stock plus pipeline are the following equalities in $\mathbb{R}$:

$$
I_0 + \sum_{0 \le t < T} r_t = I_T + \sum_{0 \le t < T} w_t,
$$

$$
I_{T+1} + P_{T+1} = I_T + P_T + (q_T - w_T).
$$

## Sources

The balances follow from the inventory model definitions. No external source is used.
