# Lucas expectations and the neutrality of money

In an overlapping-generations island economy where agents extract signals from local prices, there is a unique rational expectations equilibrium in which money is neutral in level but unobserved monetary shocks can move output, producing a Phillips-curve correlation.

**Setting.** Two-period-lived agents on two islands; the young supply labor $n$ producing output one-for-one, the old hold money. Each period the money stock moves from $m$ to $mx$ by proportional transfers, with $x$ i.i.d. with a continuous positive density on a compact interval in $(0,\infty)$; the old, and with them nominal spending, are split equally; the young split across islands in shares $\theta/2$ and $1-\theta/2$, with $\theta\in(0,2)$ i.i.d. with a continuous positive density, independent of $x$. Write $\theta_1=\theta$ and $\theta_2=2-\theta$, and let the law of $\theta$ be symmetric under $\theta\mapsto2-\theta$, so that the young face the same inference problem on both islands. Agents observe $m$ and their island's price but not $x$ or $\theta$; preferences are separable, with disutility of labor and utility of old-age consumption satisfying the source's curvature conditions.

**Theorem (Lucas 1972).** There is a unique equilibrium price function in the class of continuous functions, and on island $i$ it has the form

$$
p_i=m\,\varphi\!\left(\frac{x}{\theta_i}\right)
$$

with $\varphi$ continuous and strictly increasing. Consequently: (a) the level $m$ is neutral, scaling prices and leaving all real quantities unchanged; (b) if $x$ were publicly observed, labor supply would not depend on $x$; (c) with $x$ unobserved, the price reveals only $z=x/\theta_i$, and by market clearing the young on island $i$ supply $n_i=z/\varphi(z)$. If $z/\varphi(z)$ increases with $z$, then for a given split of the young higher money growth raises prices and output on both islands, and with them aggregate output.

## Expansion

- Show by homogeneity that equilibrium prices are proportional to $m$, reducing the problem to a function of the shocks.
- Write the young agent's labor-supply condition as a conditional expectation given the observed price and show the market-clearing condition on island $i$ depends on shocks only through $x/\theta_i$: spending $mx/2$ equals $p_in_i\theta_i/2$.
- Prove existence and uniqueness of $\varphi$ by a fixed-point argument on continuous functions, and derive comparative statics. For (c), show that $z/\varphi(z)$ is increasing under the source's restrictions on signals and preferences. That $\varphi$ increases does not suffice: for $\varphi(z)=z$ labor supply would be constant.

## Depends on

None.

## Proof depends on

None.

## Sources

- Robert E. Lucas Jr., Expectations and the neutrality of money, Journal of Economic Theory 4(2), 103-124, 1972: [doi:10.1016/0022-0531(72)90142-1](https://doi.org/10.1016/0022-0531(72)90142-1)
