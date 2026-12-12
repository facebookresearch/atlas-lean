# Hart–Moore incomplete contracts and renegotiation

With unverifiable states, voluntary trade and renegotiation, a contract can only fix a trade price and a no-trade price; the realized price is pushed into the interval between cost and value, and no contract gives both parties first-best investment incentives.

**Setting.** Use the [hold-up model](holdup-investment-renegotiation-model.md) with a single indivisible unit, $X=\{0,1\}$, value $v(\beta,\omega)$ and cost $c(\sigma,\omega)$, both differentiable in investment with $v_\beta>0$ and $c_\sigma<0$. A contract specifies a no-trade price $p_0$ and a trade price $p_1$; either party may refuse trade at $p_1$, and renegotiation proceeds by message exchange. Write $P=p_1-p_0$.

**Theorem (Hart and Moore 1988).** (i) In each state, trade occurs iff $v\ge c$, and the buyer pays $p_0$ plus, if trade occurs,

$$
\min\{\max\{c,P\},v\}.
$$

(ii) Consequently the buyer's marginal private return to investment is $\mathbb{E}[v_\beta\mathbf 1\{v>\max(P,c)\}]$ and the seller's is $\mathbb{E}[-c_\sigma\mathbf 1\{c<\min(P,v)\}]$, each weakly below its social counterpart, $\mathbb{E}[v_\beta\mathbf 1\{v>c\}]$ and $\mathbb{E}[-c_\sigma\mathbf 1\{c<v\}]$. (iii) If both first-best investments are strictly interior, the displayed marginal returns exist at that pair, and $\{v>c\}$ has positive probability there, no fixed-price contract of the stated form can implement that pair. On a positive-probability subset of efficient trade states, at least one party's marginal return is strictly below its first-best value.

## Expansion

- Show by backward induction that renegotiation moves the contract price to the nearest endpoint of $[c,v]$ whenever it lies outside.
- Differentiate the resulting payoffs in own investment to obtain the marginal returns.
- Note that first-best incentives require $P\le c$ and $P\ge v$ on $\{v>c\}$, which is impossible.

## Depends on

- [Hold-up model with specific investment and renegotiation](holdup-investment-renegotiation-model.md)

## Proof depends on

- [Hold-up model with specific investment and renegotiation](holdup-investment-renegotiation-model.md)

## Sources

- [Hart and Moore (1988), Incomplete Contracts and Renegotiation, Econometrica 56, 755](https://doi.org/10.2307/1912698)
