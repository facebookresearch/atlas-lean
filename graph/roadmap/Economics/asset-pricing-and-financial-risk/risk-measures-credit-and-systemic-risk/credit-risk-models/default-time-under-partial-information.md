# Default time under partial information

Let $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{0 \le t \le T}, Q)$ be a filtered probability space satisfying the usual conditions, with $Q$ an equivalent martingale measure, and let the firm's normalized cash balance be a standard Brownian motion $X$ with $X_0 = 0$. For $t \ge 0$ let

$$
g(t) = \sup\{ s \le t : X_s = 0 \}
$$

be the last zero of $X$ before $t$. For $\alpha > 0$, the *distress time* is

$$
\tau_\alpha = \inf\Big\{ t > 0 : t - g(t) \ge \tfrac{\alpha^2}{2} \ \text{and} \ X_s < 0 \ \text{for all} \ s \in (g(t-), t) \Big\},
$$

the first time the cash balance has been negative for $\alpha^2/2$ units of time without returning to zero, and the *default time* is

$$
\tau = \inf\{ t > \tau_\alpha : X_t = 2 X_{\tau_\alpha} \} ,
$$

the first time after $\tau_\alpha$ that the cash balance falls further by the amount $|X_{\tau_\alpha}|$. Management observes $X$, and $(\mathcal{F}_t)$ is its information.

*Market information.* Let $Y_t = X_t$ for $t < \tau_\alpha$ and $Y_t = 2 X_{\tau_\alpha} - X_t$ for $t \ge \tau_\alpha$, the cash balance reflected at the level $X_{\tau_\alpha}$ after the distress time. The market sees only whether the firm is in distress: its filtration $(\mathcal{G}_t)$ is the smallest right-continuous filtration, completed by the $Q$-null sets, to which the process $\operatorname{sign}(Y_t)$ is adapted, where $\operatorname{sign}(x) = 1$ for $x > 0$ and $\operatorname{sign}(x) = -1$ for $x \le 0$. Let $\bar g_t = \sup\{ s \le t : Y_s = 0 \}$.

*Default as a zero of $Y$.* For $t \ge \tau_\alpha$, $X_t = 2 X_{\tau_\alpha}$ exactly when $Y_t = 2X_{\tau_\alpha} - X_t = 0$, so $\tau = \inf\{ t > \tau_\alpha : Y_t = 0 \}$: the market can express the default time through the zeros of the process whose sign it observes.

The model coarsens management's information to the market's, so that a default time that management can predict is studied in the market's filtration, the setting of reduced-form credit models.

## Depends on

- The definitions use only the notions introduced on this page.

## Proof depends on

- The identity $\tau = \inf\{ t > \tau_\alpha : Y_t = 0 \}$ is the one-line computation given on the page, from the definition of $Y$.

## Sources

- U. Çetin, R. Jarrow, P. Protter and Y. Yıldırım, “Modeling credit risk with partial information”, *The Annals of Applied Probability* 14(3) (2004), 1167–1178, <https://doi.org/10.1214/105051604000000251>; the publisher's electronic reprint (differing only in pagination and typographic detail): <https://arxiv.org/abs/math/0407060v1>: Section 2 (the cash-balance model, the distress time and the default time) and Section 3 (the process $Y$, the sign function and the market filtration).
