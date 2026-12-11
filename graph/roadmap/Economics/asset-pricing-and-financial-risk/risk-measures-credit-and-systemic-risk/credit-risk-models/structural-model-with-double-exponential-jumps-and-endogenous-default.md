# Structural model with double exponential jumps and endogenous default

Fix a risk-neutral probability measure. The asset value $V$ of a firm follows the double exponential jump-diffusion

$$
\frac{dV_t}{V_{t-}} = (r - \delta) \, dt + \sigma \, dW_t + d\Big( \sum_{i=1}^{N_t} (Z_i - 1) \Big) - \lambda \xi \, dt ,
$$

where $r > 0$ is the constant risk-free rate, $\delta \ge 0$ the payout rate, $\sigma > 0$, $W$ a standard Brownian motion, $N$ a Poisson process with rate $\lambda \ge 0$, and the jump sizes $Y_i = \ln Z_i$ are i.i.d. with density

$$
f_Y(y) = p_u \eta_u e^{-\eta_u y} \mathbf{1}_{\{y \ge 0\}} + p_d \eta_d e^{\eta_d y} \mathbf{1}_{\{y < 0\}}, \qquad \eta_u > 1, \ \eta_d > 0, \ p_u, p_d \ge 0, \ p_u + p_d = 1 ;
$$

$W$, $N$ and the $Y_i$ are independent and $\xi = E[Z_i - 1]$.

*Debt structure.* The firm keeps a constant total debt principal $P > 0$ by continuously issuing new debt as old debt matures: debt is retired at rate $m > 0$ with exponentially distributed maturities of mean $1/m$, as in the model of Leland and Toft. Debt pays coupons at the rate $\rho$ per unit of principal, and coupon payments are tax-deductible at the rate $\kappa \in [0, 1)$.

*Default.* For a barrier $V_B \in (0, V_0)$, default occurs at $\tau = \inf\{ t \ge 0 : V_t \le V_B \}$, with $\tau = \infty$ if the barrier is never reached. At default a fraction $1 - \alpha$, $\alpha \in [0, 1]$, of the firm's asset value $V_\tau$ is lost, and bondholders recover the rest.

*Values.* For an initial asset value $V$ and barrier $V_B$, the value of the firm is

$$
v(V; V_B) = V + E\Big[ \int_0^\tau e^{-rt} \kappa \rho P \, dt \Big] - (1 - \alpha) E\big[ e^{-r\tau} V_\tau \big] ,
$$

the asset value plus the value of the tax shield minus the value of bankruptcy costs. Here and below, payments at default count as zero on $\{\tau = \infty\}$: there $e^{-r\tau} V_\tau := 0$. With $D(V; V_B)$ the value of all outstanding debt (coupons until default or maturity, principal at maturity if before default, and the recovery $\alpha V_\tau$ shared among debt holders at default), the value of equity is $S(V; V_B) = v(V; V_B) - D(V; V_B)$.

*Endogenous default.* Given the debt level $P$, an *endogenous default barrier* is a barrier $V_B$ that maximizes the equity value $S(V; V_B)$ over barriers satisfying *limited liability*, $S(V'; V_B) \ge 0$ for all $V' \ge V_B$. An *optimal capital structure* is a debt level $P > 0$ for which there is an endogenous barrier $V_B$ such that this pair gives a firm value at least as large as every pair of a debt level $P' > 0$ and an endogenous barrier for $P'$. Neither the existence nor the uniqueness of an endogenous barrier is assumed.

The model combines the endogenous-default structural model of Leland and Toft with two-sided jumps in the asset value. With downward jumps the asset value can cross the barrier by a jump, so default can come as a surprise and the overshoot $V_B - V_\tau$ can be positive.

## Expansion

Statement prerequisites:

- The definitions use only the notions introduced on this page.

Proof prerequisites:

- The page states definitions only; nothing on it needs a proof.

## Sources

- N. Chen and S. G. Kou, “Credit spreads, optimal capital structure, and implied volatility with endogenous default and jump risk”, *Mathematical Finance* 19(3) (2009), 343–378, <https://doi.org/10.1111/j.1467-9965.2009.00375.x>; published version hosted by the first author: <https://www1.se.cuhk.edu.hk/~nchenweb/Publications/credit5.pdf>: Section 2 (asset model (2.1), the jump-size density, debt issuance (2.2), coupons and tax deduction, default payments, firm value, debt value and equity) and Section 3.1 (the equity maximization problems (3.1)–(3.3) with the limited liability constraint).
- H. E. Leland and K. B. Toft, “Optimal capital structure, endogenous bankruptcy, and the term structure of credit spreads”, *The Journal of Finance* 51(3) (1996), 987–1019, <https://doi.org/10.1111/j.1540-6261.1996.tb02714.x>: the diffusion model with constant debt principal.
