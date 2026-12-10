# Bid–ask spread at a fixed interdealer price

Let $r > 0$, $\delta > 0$, $\lambda_u, \lambda_d \ge 0$, $\rho \ge 0$, $z \in [0, 1]$ and $M \in \mathbb R$. Suppose that real numbers $V_{ho}, V_{hn}, V_{lo}, V_{ln}$ satisfy

$$\begin{aligned}
(r + \lambda_d)\, V_{ho} &= 1 + \lambda_d V_{lo},\\
(r + \lambda_d + \rho)\, V_{hn} &= \lambda_d V_{ln} + \rho\,(V_{ho} - A),\\
(r + \lambda_u)\, V_{ln} &= \lambda_u V_{hn},\\
(r + \lambda_u + \rho)\, V_{lo} &= 1 - \delta + \lambda_u V_{ho} + \rho\,(V_{ln} + B),
\end{aligned}$$

where $A = z V_h + (1 - z) M$ and $B = z V_l + (1 - z) M$ with $V_h = V_{ho} - V_{hn}$ and $V_l = V_{lo} - V_{ln}$. These are the stationary value equations of an investor in the [over-the-counter market](investor-type-mass-dynamics.md) who cannot meet other investors, meets marketmakers at intensity $\rho$, buys at the ask $A$ when of type $hn$ and sells at the bid $B$ when of type $lo$. Then

$$V_h - V_l = \frac{\delta}{r + \lambda_u + \lambda_d + \rho(1 - z)}, \qquad A - B = \frac{z\delta}{r + \lambda_u + \lambda_d + \rho(1 - z)} .$$

In particular, for $0 < z < 1$ the spread $A - B$ is strictly decreasing in $\rho$: of two such investors facing the same interdealer price, the one who meets marketmakers less often faces the wider spread.

## Depends on

- [Investor-type masses in an over-the-counter market with search](investor-type-mass-dynamics.md)

## Proof depends on

None.

## Proof

Write $k = \rho(1 - z)$. Subtracting the second equation from the first multiplied out as $(r + \lambda_d + \rho) V_{ho} = (r + \lambda_d) V_{ho} + \rho V_{ho}$ gives $(r + \lambda_d + \rho) V_h = 1 + \lambda_d V_l + \rho A$, and with $A = V_h - (1 - z)(V_h - M)$ this is $(r + \lambda_d + k) V_h = 1 + \lambda_d V_l + k M$. Subtracting $(r + \lambda_u + \rho) V_{ln}$ from the fourth equation and using the third gives $(r + \lambda_u + \rho) V_l = 1 - \delta + \lambda_u V_h + \rho B$, and with $B = V_l - (1 - z)(V_l - M)$ this is $(r + \lambda_u + k) V_l = 1 - \delta + \lambda_u V_h + k M$. Subtracting the second reduced equation from the first gives $(r + \lambda_u + \lambda_d + k)(V_h - V_l) = \delta$, which is the first formula since $r + \lambda_u + \lambda_d + k > 0$. Finally $A - B = z (V_h - V_l)$. For $0 < z < 1$ and $\delta > 0$ the denominator is strictly increasing in $\rho$, so the spread is strictly decreasing in $\rho$.

## Sources

- D. Duffie, N. Gârleanu and L. H. Pedersen, "Over-the-counter markets", *Econometrica* 73(6):1815–1847, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00639.x>, read from an author-hosted copy in the journal layout: Section 6, equation (19); Appendix, the value equations for a fixed interdealer price and (A.9) in the proof of Theorem 4.
