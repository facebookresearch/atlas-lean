# Selling units to buyers with unit demand

A seller with cost function $C$ faces $n$ buyers, each wanting one unit. Buyer $i$ privately knows his valuation $v_i \in [0, \bar v)$ ($\bar v = \infty$ allowed); in the benchmark the valuations are independent draws from a distribution $F$ with a positive continuous density $f$. A (direct) mechanism assigns to each valuation profile $v$ an allocation $x(v) \in \{0, 1\}^n$, or a lottery over allocations, and payments $t(v) \in \mathbb{R}^n$; buyer $i$'s utility is $v_i x_i - t_i$ and the seller's profit is $\sum_i t_i - C(\sum_i x_i)$.

(1) The mechanism is an *interim mechanism* if it is Bayesian incentive compatible,

$$
\mathbb{E}_{v_{-i} \mid v_i}[v_i x_i(v) - t_i(v)] \ge \mathbb{E}_{v_{-i} \mid v_i}[v_i x_i(\hat v_i, v_{-i}) - t_i(\hat v_i, v_{-i})]
$$

for all $i$, $v_i$, $\hat v_i$, and interim individually rational, $\mathbb{E}_{v_{-i} \mid v_i}[v_i x_i(v) - t_i(v)] \ge 0$.

(2) It is an *ex post mechanism* if it is dominant-strategy incentive compatible, $v_i x_i(v) - t_i(v)$ $\ge v_i x_i(\hat v_i, v_{-i}) - t_i(\hat v_i, v_{-i})$ for all $i$, $v$, $\hat v_i$, and ex post individually rational, $v_i x_i(v) - t_i(v) \ge 0$ for all $i$ and $v$.

(3) A *pricing mechanism* has, for each buyer $i$, a pricing rule $p_i$ and a subsidy rule $s_i$, functions of the others' valuations $v_{-i}$ with values in $\mathbb{R}_+$: buyer $i$ receives a unit, $x_i(v) = 1$, if $v_i > p_i(v_{-i})$, does not if $v_i < p_i(v_{-i})$, and pays $t_i(v) = p_i(v_{-i})\,x_i(v) - s_i(v_{-i})$. A *posted price* is the pricing mechanism with $p_i \equiv p^*$ and $s_i \equiv 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section I (pp. 511–512).
