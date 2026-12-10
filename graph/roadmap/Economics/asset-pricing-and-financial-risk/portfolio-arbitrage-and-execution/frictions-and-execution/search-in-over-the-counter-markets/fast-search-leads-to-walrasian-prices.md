# Fast search leads to Walrasian prices when high-type investors outnumber the supply

Fix $r, \delta, \lambda_u, \lambda_d > 0$, $q, z \in [0, 1]$ and $0 < s < y = \lambda_u/(\lambda_u + \lambda_d)$, and let the *Walrasian masses* be $\mu^*_{ho} = s$, $\mu^*_{hn} = y - s$, $\mu^*_{lo} = 0$, $\mu^*_{ln} = 1 - y$, with Walrasian price $P^* = 1/r$. For a sequence $(\lambda_k, \rho_k)$ of positive search intensities, let $\mu^k$ be the [steady state of the investor-type masses](steady-state-of-investor-type-masses.md) and $A_k, B_k, P_k$ the [steady-state prices](steady-state-reservation-values-and-prices.md).

1. If $\lambda_k \to \infty$ and $0 < q < 1$, with $(\rho_k)$ arbitrary, then $\mu^k \to \mu^*$ and $A_k, B_k, P_k \to 1/r$.
2. If $\rho_k \to \infty$ and $z < 1$, with $(\lambda_k)$ arbitrary, then $\mu^k \to \mu^*$ and $A_k, B_k, P_k \to 1/r$.
3. If $z = 1$, $\lambda_k = \lambda > 0$ is constant and $(\rho_k)$ is strictly increasing with $\rho_k \to \infty$, then $\mu^k \to \mu^*$ and the bid–ask spread $A_k - B_k$ is strictly increasing in $k$.

## Depends on

- [Steady state of the investor-type masses when high-type investors outnumber the asset supply](steady-state-of-investor-type-masses.md)
- [Steady-state reservation values and prices in the over-the-counter market](steady-state-reservation-values-and-prices.md)

## Proof depends on

- [Steady state of the investor-type masses when high-type investors outnumber the asset supply](steady-state-of-investor-type-masses.md)
- [Steady-state reservation values and prices in the over-the-counter market](steady-state-reservation-values-and-prices.md)

## Proof

The steady-state component $x = \mu_{lo}$ is the root in $(0, 1)$ of

$$Q(x) = 2\lambda x^2 + (2\lambda(y - s) + \rho + \lambda_u + \lambda_d)x - \lambda_d s,$$

and $\mu_{hn} = y - s + x$, $\mu_{ho} = s - x$, $\mu_{ln} = 1 - y - x$. Since $Q(x) > 0$ wherever $(2\lambda(y - s) + \rho)x > \lambda_d s$, the root satisfies $x \le \lambda_d s/(2\lambda(y - s))$ and $x \le \lambda_d s/\rho$. So $\mu^k_{lo} \to 0$, hence $\mu^k \to \mu^*$, whenever $\lambda_k \to \infty$ or $\rho_k \to \infty$, and $\lambda_k \mu^k_{lo} \le \lambda_d s/(2(y - s))$ is bounded in every case.

By the price page, $A, B, P$ lie between $V_l$ and $V_h$, and $V_l, V_h \to 1/r$ as soon as $\psi_u \to \infty$ with $\psi_d$ bounded, since $\psi_d \le r + \psi_d$ and both fractions $\frac{r + \psi_d}{r + \psi_u + \psi_d}$ and $\frac{\psi_d}{r + \psi_u + \psi_d}$ then tend to $0$. Here

$$\psi_d = \lambda_d + 2\lambda_k \mu^k_{lo}(1 - q) \le \lambda_d + \lambda_d s/(y - s)$$

 is bounded. In part 1,

$$\psi_u \ge 2\lambda_k \mu^k_{hn} q \ge 2\lambda_k (y - s) q \to \infty$$

because $q > 0$; in part 2, $\psi_u \ge \rho_k (1 - z) \to \infty$ because $z < 1$. This proves parts 1 and 2.

For part 3, $z = 1$ gives $A - B = \delta/(r + \psi_u + \psi_d)$ with

$$\psi_u + \psi_d = \lambda_u + \lambda_d + 2\lambda(q \mu_{hn} + (1 - q)\mu_{lo}) = \lambda_u + \lambda_d + 2\lambda(q(y - s) + \mu_{lo}).$$

As a function of $\rho$, the coefficient of $x$ in $Q$ is strictly increasing, so for $\rho < \rho'$ the corresponding polynomials satisfy $Q_{\rho'}(x) > Q_\rho(x)$ for $x > 0$; at the root $x_\rho > 0$ of $Q_\rho$ this gives $Q_{\rho'}(x_\rho) > 0$, and as $Q_{\rho'}$ is negative at $0$ and increasing on $[0, \infty)$, its positive root is smaller: $x_{\rho'} < x_\rho$. Hence $\mu_{lo}$ strictly decreases along the strictly increasing sequence $\rho_k$, so $\psi_u + \psi_d$ strictly decreases (as $\lambda > 0$) and $A_k - B_k$ strictly increases. The masses converge to $\mu^*$ by the first paragraph.

## Sources

- D. Duffie, N. Gârleanu and L. H. Pedersen, "Over-the-counter markets", *Econometrica* 73(6):1815–1847, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00639.x>, read from an author-hosted copy in the journal layout: Section 4, the Walrasian masses (17) and price (18) and Theorem 3; Appendix, the proof of Theorem 3. This page treats the case $s < \lambda_u/(\lambda_u + \lambda_d)$ of Condition 1; the cases $s \ge \lambda_u/(\lambda_u + \lambda_d)$ are on the page on the steady state with a large asset supply.
