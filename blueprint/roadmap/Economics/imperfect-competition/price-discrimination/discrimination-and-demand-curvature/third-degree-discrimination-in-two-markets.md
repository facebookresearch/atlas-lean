# Monopoly third-degree discrimination in two markets

A monopolist with constant marginal cost $c \ge 0$ sells one good in two separate markets $k = 1, 2$. Demand in market
$k$ at price $p$ is $q_k(p)$, independent of the price in the other market; on an open interval $J$ of prices with
$q_k > 0$ on $J$, each $q_k$ is twice differentiable with $q_k' < 0$, and the profit function
$\pi_k(p) = (p - c)\,q_k(p)$ is strictly concave, $\pi_k''(p) = 2 q_k'(p) + (p - c)\,q_k''(p) < 0$. Write
$\varepsilon_k(p) = -p\,q_k'(p)/q_k(p)$ for the price elasticity, the negative of the
[point price elasticity](../../../partial-equilibrium-and-public-economics/price-elasticity-of-demand/point-elasticity.md)
of $q_k$ at $p$, $L(p) = (p - c)/p$ for the Lerner index and
$\alpha_k(p) = -p\,q_k''(p)/q_k'(p)$ for the convexity (curvature) of direct demand.

Under *full discrimination* the firm charges in each market the price $p_k^* \in J$ that maximizes $\pi_k$; under
*uniform pricing* it charges the single price $\bar p \in J$ that maximizes $\pi_1 + \pi_2$, at which both markets are
served. When the two discriminatory prices lie on opposite sides of $\bar p$, the market with $p_k^* < \bar p$ is the *weak
market* $w$ and the other the *strong market* $s$. Consumers' utility is quasi-linear in money, so at a price $p$ at
which $q_k$ is defined and integrable on $[p, \infty)$, the *consumer surplus* in market $k$ is
$CS_k(p) = \int_p^\infty q_k(x)\,dx$; *social welfare* is the sum over the two markets of consumer surplus and profit,
$\sum_k \bigl(CS_k(p_k) + \pi_k(p_k)\bigr)$ at prices $(p_1, p_2)$.

## Depends on

- [Point price elasticity of demand](../../../partial-equilibrium-and-public-economics/price-elasticity-of-demand/point-elasticity.md)

## Proof depends on

None.

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section I (the model, strict concavity, the elasticity, Lerner index and curvature, weak and strong
  markets, welfare). The source assumes quasi-linear utility and defines social welfare as consumer surplus plus
  profit; the integral formula for consumer surplus, and the integrability of $q_k$ on $[p, \infty)$ that it needs,
  are stated by this page.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
