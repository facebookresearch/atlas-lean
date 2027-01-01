# Noor temptation and revealed preference

Infinite-horizon menu preferences satisfying Noor's axioms have a self-control representation with exponentially discounted commitment utility and a temptation utility discounted by a general, possibly hyperbolic, function, identified from observable menu rankings.

**Setting.** Let $Z$ be a compact metric consumption space and $\mathcal{Z}$ the space of recursive consumption problems: nonempty compact sets of lotteries over pairs $(c,x)$ of current consumption and continuation problem. Let $\succsim$ be a preference on $\mathcal{Z}$.

**Theorem (Noor 2011).** If $\succsim$ satisfies the axioms of the paper, then there are $\delta\in(0,1)$, a continuous $u:Z\to\mathbb{R}$, a temptation utility $V$ on lotteries over $Z\times\mathcal{Z}$, and a unique continuous $W:\mathcal{Z}\to\mathbb{R}$ representing $\succsim$ with

$$
W(z)=\max_{\mu\in z}\Bigl\{\int\bigl[u(c)+\delta W(x)\bigr]\,d\mu+V(\mu)\Bigr\}-\max_{\nu\in z}V(\nu),
$$

where on committed consumption streams $(c_0,c_1,\dots)$ the temptation utility takes the form $\sum_{t\ge0}D(t)\,v(c_t)$ for a continuous $v$ and a discount function $D$ with $D(0)=1$ that need not be exponential.

**Conventions.** Commitment utility is time consistent; present-biased temptation corresponds to $D(t)/\delta^{t}$ decreasing.

## Expansion

- Apply the static self-control representation to each period's menus.
- Use stationarity to show commitment utility is the discounted recursion $u(c)+\delta W(x)$.
- Use the temptation axioms to identify the temptation ranking of committed streams and its discount function $D$.
- Close the recursion by a contraction argument.

## Depends on

- [Gul–Pesendorfer dynamic self-control preferences](gul-pesendorfer-dynamic-self-control.md)

## Proof depends on

- [Gul–Pesendorfer temptation and self-control representation](gul-pesendorfer-temptation.md)

## Sources

- [Noor (2011), Temptation and Revealed Preference, Econometrica 79](https://doi.org/10.3982/ecta5800)
