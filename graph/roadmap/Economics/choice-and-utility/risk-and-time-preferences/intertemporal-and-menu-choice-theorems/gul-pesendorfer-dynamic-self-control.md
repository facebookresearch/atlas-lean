# Gul–Pesendorfer dynamic self-control preferences

Infinite-horizon preferences over recursive consumption problems that satisfy stationarity, independence and set betweenness are represented recursively by discounted commitment utility plus current temptation, minus the cost of self-control.

**Setting.** Let $Z$ be a compact metric space of consumption. A consumption problem is a nonempty compact set of lotteries over pairs $(c,x)$ of current consumption $c\in Z$ and continuation problem $x$; the space $\mathcal{Z}$ of problems is the compact metric space homeomorphic to the nonempty compact subsets of $\Delta(Z\times\mathcal{Z})$. Let $\succsim$ be a preference on $\mathcal{Z}$.

**Theorem (Gul and Pesendorfer 2004).** If $\succsim$ satisfies the axioms of the paper (weak order, continuity, independence, set betweenness, stationarity, and the separability axioms making temptation depend only on current consumption), then there are $\delta\in(0,1)$, continuous $u,v:Z\to\mathbb{R}$ and a unique continuous $W:\mathcal{Z}\to\mathbb{R}$ representing $\succsim$ with

$$
W(z)=\max_{\mu\in z}\int\bigl[u(c)+v(c)+\delta W(x)\bigr]\,d\mu(c,x)-\max_{\nu\in z}\int v(c)\,d\nu(c,x).
$$

**Conventions.** For singleton problems $W$ reduces to discounted expected utility with $u$; $v$ measures temptation by current consumption.

## Expansion

- Construct $\mathcal{Z}$ as the fixed point of the compact-menu operator.
- Apply the static temptation representation to $\succsim$ on menus of lotteries over $Z\times\mathcal{Z}$, giving affine commitment and temptation utilities.
- Use stationarity and separability to write commitment utility as $u(c)+\delta W(x)$ and temptation as $v(c)$.
- Show the recursion defines a contraction with unique fixed point $W$.

## Depends on

- [Gul–Pesendorfer temptation and self-control representation](gul-pesendorfer-temptation.md)

## Proof depends on

- [Gul–Pesendorfer temptation and self-control representation](gul-pesendorfer-temptation.md)

## Sources

- [Gul and Pesendorfer (2004), Self-Control and the Theory of Consumption, Econometrica 72](https://doi.org/10.1111/j.1468-0262.2004.00480.x)
