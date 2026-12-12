# Repeated moral-hazard model with promised utility

An infinite-horizon principal–agent relation in which the agent privately chooses effort each period, output is public, and a long-term contract maps output histories to pay; the agent's discounted continuation utility summarizes the contract.

**Setting.** Time is $t=0,1,2,\dots$. Effort lies in a finite set $A$ and output in a finite set $Y$. Given effort $a$, output $y$ is drawn independently across periods with probability $p(y\mid a)>0$ for every $y\in Y$ and $a\in A$ (full support). Pay lies in a compact interval $C\subset\mathbb{R}$. The agent's flow utility is $u(c)-\psi(a)$ with $u$ continuous, strictly increasing and strictly concave on $C$ and $\psi:A\to\mathbb{R}$. Both parties discount with $\beta\in(0,1)$; the principal is risk neutral with flow payoff $y-c$. A history is $h^t=(y_0,\dots,y_{t-1})$, with $h^0$ empty.

**Definition (contract, promised utility).** A contract is a pair of maps $a_t(h^t)\in A$ and $c_t(h^t,y_t)\in C$. The agent's continuation utility after $h^t$ under obedience is

$$
W_t(h^t)=\mathbb{E}\Big[\sum_{s\ge t}(1-\beta)\beta^{s-t}\big(u(c_s)-\psi(a_s)\big)\,\Big|\,h^t\Big],
$$

and the promised utility of the contract is $w=W_0$. It satisfies promise keeping

$$
W_t(h^t)=\sum_{y\in Y}p(y\mid a_t)\big[(1-\beta)u(c_t(h^t,y))+\beta W_{t+1}(h^t,y)\big]-(1-\beta)\psi(a_t).
$$

The contract is incentive compatible if obedience is optimal against every deviation strategy; since flow payoffs are bounded, by the one-shot deviation principle this holds if and only if, for every $h^t$ and every $a'\in A$, replacing $a_t$ by $a'$ in the right side above does not raise it. The principal's value $V(w)$ is the supremum of $\mathbb{E}\sum_{t\ge0}(1-\beta)\beta^t(y_t-c_t)$ over incentive-compatible contracts with $W_0=w$.

**Conventions.** The factor $1-\beta$ normalizes values to per-period units. Participation requires $w\ge\underline{w}$ for an outside value $\underline{w}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Spear and Srivastava (1987), On Repeated Moral Hazard with Discounting, Review of Economic Studies 54](https://doi.org/10.2307/2297484)
- [Rogerson (1985), Repeated Moral Hazard, Econometrica 53](https://doi.org/10.2307/1911724)
- Static benchmark: [Grossman and Hart (1983), An Analysis of the Principal-Agent Problem, Econometrica 51](https://doi.org/10.2307/1912246)
