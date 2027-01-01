# Santos-Woodford no bubbles under finite aggregate wealth

In sequential-market economies with possibly incomplete markets and borrowing limits, assets in positive net supply cannot carry bubbles when the present value of the aggregate endowment is finite and agents are uniformly impatient. So bubbles require infinite aggregate wealth or patient agents.

**Setting.** An infinite-horizon economy on an event tree with finitely many successors per node has at most $N$ agents at each node, each with monotone preferences over nonnegative consumption of a single good. An agent $h$ chooses consumption $c^h_t$ and a portfolio $z^h_t$ with

$$
c^h_t+q_t\cdot z^h_t\le e^h_t+(q_t+d_t)\cdot z^h_{t-1},\qquad q_t\cdot z^h_t\ge-B^h_t,
$$

where $q_t\ge0$ are asset prices, $d_t\ge0$ dividends, $e^h_t\ge0$ endowments and $B^h_t\ge0$ given borrowing limits. Markets may be incomplete. In equilibrium $\sum_hz^h_t=Z$, the constant net supply, with $Z\ge0$. Let $\pi$ be a strictly positive state-price process that prices all assets as in the [Rational bubble](rational-bubble.md) definition, and let $\bar e_t=\sum_he^h_t+d_t\cdot Z$ be the aggregate resources.

**Uniform impatience.** There is $\gamma\in(0,1)$ such that at every node every agent strictly prefers $(c^h_t+\bar e_t,\ \gamma c^h_{t+1},\ \gamma c^h_{t+2},\dots)$ to the equilibrium continuation $(c^h_t,c^h_{t+1},c^h_{t+2},\dots)$.

**Theorem (after Santos and Woodford 1997).** Under uniform impatience, if

$$
\sum_{t\ge0}\mathbb{E}[\pi_t\bar e_t]<\infty,
$$

then every asset in strictly positive net supply has zero bubble at every node, and fiat money (zero dividends, positive supply) has zero value.

Here the expectation weights the deflator $\pi_t$ with the probabilities of the nodes; in terms of Arrow prices the sum runs over all nodes without weights.

**Several goods and countably many agents.** The bound $N$ and the single good are not essential. Let there be finitely many goods at each node, let $c^h_t$ and $e^h_t$ be bundles, and use their spot values in the budgets and in $\bar e_t$. Let there be countably many agents with $\sum_hq_t\cdot z^h_t=q_t\cdot Z$, and let every portfolio constraint that admits $z^h_t$ also admit $\gamma z^h_t$. Instead of uniform impatience, suppose that there are $\gamma\in(0,1)$, a constant $C$ and bundles of spot value $a^h_t$ with $\sum_ha^h_t\le C\bar e_t$ at every node such that every agent would strictly gain from the equilibrium continuation by adding this bundle to $c^h_t$ and multiplying all later consumption by $\gamma$. Then the theorem holds with the same proof. Which restrictions on preferences and portfolios give such bundles in a general sequential market is a question of its own.

## Expansion

- An agent may keep only the fraction $\gamma$ of the portfolios from date $t$ on. The borrowing limits still hold, consumption $\gamma c^h_s$ stays affordable at the later dates $s>t$, and $(1-\gamma)\,q_t\cdot z^h_t$ is free for consumption now. By uniform impatience and optimality this amount is less than $\bar e_t$, so $q_t\cdot z^h_t<\bar e_t/(1-\gamma)$.
- Summing over the agents at the node gives $q_t\cdot Z\le N\bar e_t/(1-\gamma)$. This step controls the aggregate. With countably many agents at a node the same comparison gives $(1-\gamma)\,q_t\cdot z^h_t<a^h_t$, and the sum is at most $C\bar e_t/(1-\gamma)$.
- The present value of endowments is finite, so $\mathbb{E}[\pi_tq_t\cdot Z]\to0$. The bubble components $b_t\ge0$ satisfy $\pi_tb_t=\mathbb{E}_t[\pi_{t+1}b_{t+1}]$ and $b_t\le q_t$. Hence $\mathbb{E}[\pi_tb_t\cdot Z]$ is constant and tends to $0$, and $b_t\cdot Z=0$.

## Depends on

- [Rational bubble](rational-bubble.md)

## Proof depends on

- [Rational bubble](rational-bubble.md)

## Sources

- [Santos and Woodford (1997), Rational Asset Pricing Bubbles, Econometrica 65(1), 19-57](https://doi.org/10.2307/2171812)
