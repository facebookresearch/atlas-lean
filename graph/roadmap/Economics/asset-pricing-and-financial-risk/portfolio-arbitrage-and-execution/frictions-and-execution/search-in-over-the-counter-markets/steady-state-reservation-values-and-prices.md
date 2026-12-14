# Steady-state reservation values and prices in the over-the-counter market

Consider the [investor-type mass dynamics](investor-type-mass-dynamics.md) at its [steady state](steady-state-of-investor-type-masses.md) with $0 < s < y = \lambda_u/(\lambda_u + \lambda_d)$, so that $\mu_{lo} < \mu_{hn}$. Let $r > 0$ be the discount rate, $\delta > 0$ the holding cost of a low-type owner, $q \in [0, 1]$ the bargaining power of a selling investor against a buying investor, and $z \in [0, 1]$ that of a marketmaker against an investor. Call real numbers $V_{ho}, V_{hn}, V_{lo}, V_{ln}, P, A, B, M$ a *steady-state value and price system* if

$$\begin{aligned}
(r + \lambda_u + 2\lambda\mu_{hn} + \rho)\, V_{lo} &= \lambda_u V_{ho} + 2\lambda\mu_{hn} P + \rho B + (2\lambda\mu_{hn} + \rho) V_{ln} + 1 - \delta,\\
(r + \lambda_u)\, V_{ln} &= \lambda_u V_{hn},\\
(r + \lambda_d)\, V_{ho} &= \lambda_d V_{lo} + 1,\\
(r + \lambda_d + 2\lambda\mu_{lo} + \rho)\, V_{hn} &= \lambda_d V_{ln} + (2\lambda\mu_{lo} + \rho) V_{ho} - 2\lambda\mu_{lo} P - \rho A,
\end{aligned}$$

and, with the reservation values $V_l = V_{lo} - V_{ln}$ and $V_h = V_{ho} - V_{hn}$, $P = (1 - q) V_l + q V_h$, $A = z V_h + (1 - z) M$, $B = z V_l + (1 - z) M$ and $M = V_h$. Then, with $\psi_d = \lambda_d + 2\lambda\mu_{lo}(1 - q)$ and $\psi_u = \lambda_u + 2\lambda\mu_{hn} q + \rho(1 - z)$, every such system has

$$V_l = \frac1r - \frac{\delta}{r}\,\frac{r + \psi_d}{r + \psi_u + \psi_d}, \qquad V_h = \frac1r - \frac{\delta}{r}\,\frac{\psi_d}{r + \psi_u + \psi_d}, \qquad V_h - V_l = \frac{\delta}{r + \psi_u + \psi_d} > 0,$$

and therefore

$$A = \frac1r - \frac{\delta}{r}\,\frac{\psi_d}{r + \psi_u + \psi_d}, \quad B = \frac1r - \frac{\delta}{r}\,\frac{z r + \psi_d}{r + \psi_u + \psi_d}, \quad P = \frac1r - \frac{\delta}{r}\,\frac{(1 - q) r + \psi_d}{r + \psi_u + \psi_d},$$

with bid–ask spread $A - B = z\delta/(r + \psi_u + \psi_d)$ and $B \le P \le A$ when $q \ge 1 - z$, $B \le A$ always. Conversely, these values of $V_l, V_h, P, A, B, M$ extend to a steady-state value and price system.

## Depends on

- [Steady state of the investor-type masses when high-type investors outnumber the asset supply](steady-state-of-investor-type-masses.md)

## Proof depends on

- [Steady state of the investor-type masses when high-type investors outnumber the asset supply](steady-state-of-investor-type-masses.md)

## Proof

Subtract $(r + \lambda_u + 2\lambda\mu_{hn} + \rho) V_{ln}$ from the first equation and use $(r + \lambda_u) V_{ln} = \lambda_u V_{hn}$:

$$(r + \lambda_u + 2\lambda\mu_{hn} + \rho) V_l = \lambda_u V_h + 2\lambda\mu_{hn} P + \rho B + 1 - \delta.$$

Substituting $P = V_l + q (V_h - V_l)$ and $B = V_l + (1 - z)(V_h - V_l)$ (as $M = V_h$) gives

$$(r + \psi_u) V_l - \psi_u V_h = 1 - \delta .$$

Subtract the fourth equation from the third multiplied out as

$$(r + \lambda_d + 2\lambda\mu_{lo} + \rho) V_{ho} = (r + \lambda_d) V_{ho} + (2\lambda\mu_{lo} + \rho) V_{ho}:$$

$$(r + \lambda_d + 2\lambda\mu_{lo} + \rho) V_h = \lambda_d V_l + 1 + 2\lambda\mu_{lo} P + \rho A.$$

Substituting $P = V_h - (1 - q)(V_h - V_l)$ and $A = V_h$ gives

$$(r + \psi_d) V_h - \psi_d V_l = 1 .$$

The determinant of this $2 \times 2$ system is

$$(r + \psi_u)(r + \psi_d) - \psi_u \psi_d = r (r + \psi_u + \psi_d) > 0,$$

 since $\psi_u, \psi_d \ge 0$. Cramer's rule gives $V_l = ((1 - \delta)(r + \psi_d) + \psi_u)/(r(r + \psi_u + \psi_d))$ and $V_h = (r + \psi_u + (1 - \delta)\psi_d)/(r(r + \psi_u + \psi_d))$, which are the stated formulas, and their difference is $\delta/(r + \psi_u + \psi_d)$. The prices follow: $A = V_h$, $B = z V_l + (1 - z) V_h$ and $P = (1 - q) V_l + q V_h$ are the stated convex combinations, $A - B = z (V_h - V_l)$, and $B \le A$; $P \le A$ always and $B \le P$ exactly when $z \ge 1 - q$, since $A - P = (1 - q)(V_h - V_l)$ and $P - B = (q + z - 1)(V_h - V_l)$. Conversely, given these $V_l, V_h$ and the prices, put $V_{hn} = (r + \lambda_u) V_{ln}/\lambda_u$ (here $\lambda_u > 0$), $V_{lo} = V_l + V_{ln}$ and $V_{ho} = V_h + V_{hn}$. The third equation becomes linear in $V_{ln}$ with coefficient

$$(r + \lambda_d)(r + \lambda_u)/\lambda_u - \lambda_d = r(r + \lambda_u + \lambda_d)/\lambda_u \ne 0,$$

so it fixes $V_{ln}$; the second and third equations then hold, and the first and fourth hold because, given those two, they are equivalent to the two reduced equations above.

## Sources

- D. Duffie, N. Gârleanu and L. H. Pedersen, "Over-the-counter markets", *Econometrica* 73(6):1815–1847, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00639.x>, read from an author-hosted copy in the journal layout: Section 2, equations (10)–(13), Condition 1 and the prices (14)–(16) of Theorem 2; Appendix, the proof of Theorem 2, equations (A.5)–(A.7).
