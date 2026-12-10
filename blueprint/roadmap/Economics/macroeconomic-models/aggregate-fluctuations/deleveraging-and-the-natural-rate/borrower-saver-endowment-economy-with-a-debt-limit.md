# Borrower–saver endowment economy with a debt limit

Two representative agents $i \in \{s, b\}$ each receive a constant endowment $\tfrac12 Y$ per period and maximize
$\mathbb{E}_t\sum_t\beta(i)^t\log C_t(i)$ with $\beta(s) = \beta > \beta(b)$. They trade one-period risk-free real bonds: with $D_t(i)$ the debt of
agent $i$ (negative for assets), $D_t(i) = (1 + r_{t-1})D_{t-1}(i) - \tfrac12 Y + C_t(i)$, subject to the debt limit $(1 + r_t)D_t(i) \le D^{high}$,
where $0 < D^{high} < \tfrac12(\beta/(1-\beta))Y$. Goods clear, $C^s_t + C^b_t = Y$. In a steady state (constant consumption and debt) the saver's
Euler equation $1/C^s_t = (1 + r_t)\beta\,\mathbb{E}_t[1/C^s_{t+1}]$ gives $r = (1-\beta)/\beta$. Because the borrower is more impatient than the saver, in the steady state
the borrower borrows up to the limit, $(1 + r)D^b = D^{high}$, so that

$$C^b = \tfrac12 Y - \frac{r}{1+r}D^{high} = \tfrac12 Y - (1-\beta)D^{high},\qquad C^s = \tfrac12 Y + \frac{r}{1+r}D^{high}.$$

## Depends on

None.

## Proof depends on

None.

## Sources

- G. B. Eggertsson and P. Krugman, "Debt, deleveraging, and the liquidity trap: a Fisher–Minsky–Koo approach", *Quarterly Journal of Economics* 127(3):1469–1513, 2012, <https://doi.org/10.1093/qje/qjs023>, Section II.
