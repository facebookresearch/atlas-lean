# Aggregate demand and supply after a deleveraging shock

This page extends the [borrower–saver endowment economy with a debt limit](borrower-saver-endowment-economy-with-a-debt-limit.md) to endogenous
output with sticky prices. A fraction $\chi_s$ of agents are savers and $\chi_b = 1 - \chi_s$ are borrowers, both in $(0, 1)$. The debt limit falls from
$D^{high}$ to $\bar D$. The model is split into a short run $S$, in which the unanticipated shock hits, and a long run $L$, in which
$\hat Y_L = \hat C^b_L = \hat C^s_L = \pi_L = 0$ and $i_L = \bar r = \log\beta^{-1}$. In the short run the economy is described by the source's
log-linear equations:

$$\hat C^b_S = \hat I^b_S - \hat D + \gamma_D\pi_S - \gamma_D\beta(i_S - \bar r),\qquad \hat C^s_S = -\sigma(i_S - \bar r),$$

$$\hat I^b_S = \mu\hat Y_S - \chi_s\omega^{-1}\chi_b^{-1}(i_S - \bar r),\qquad \hat Y_S = \chi_s\hat C^s_S + \chi_b\hat C^b_S,\qquad \pi_S = \kappa\hat Y_S,$$

where:

- $\gamma_D = \bar D/\bar Y > 0$ and $\hat D = (D^{high} - \bar D)/\bar Y > 0$;
- $\sigma > 0$ is the intertemporal elasticity and $\omega > 0$ the inverse labor-supply elasticity parameter;
- the constant $\mu$ is

    $$\mu = (1 + \omega^{-1})(\omega + \sigma^{-1}) - \sigma^{-1}\omega^{-1}\chi_b^{-1},$$

    and $\kappa \ge 0$ is the slope of aggregate supply.

Monetary policy sets $i_S = \max(0, r^n_S + \phi_\pi\pi_S)$. Assume $1 - \chi_b(\mu + \kappa\gamma_D) > 0$, and write $A = \chi_s(\omega^{-1} + \sigma) + \chi_b\gamma_D\beta > 0$.

1. *Aggregate demand.* For given $i_S$,

    $$(1 - \chi_b\mu)\hat Y_S = -A(i_S - \bar r) - \chi_b\hat D + \chi_b\gamma_D\pi_S .$$

2. *Zero lower bound.* If $i_S = 0$,

    $$\hat Y_S = \Gamma - \frac{\chi_b}{1 - \chi_b(\mu + \kappa\gamma_D)}\hat D,\qquad \pi_S = \kappa\hat Y_S,\qquad \Gamma = \frac{A\bar r}{1 - \chi_b(\mu + \kappa\gamma_D)} > 0,$$

    and $\hat Y_S < 0$ if and only if $\chi_b\hat D > A\bar r$.

3. *Backward-bending demand.* At $i_S = 0$, aggregate demand slopes upward in the $(\hat Y_S, \pi_S)$ plane, $d\pi_S/d\hat Y_S = (1 - \chi_b\mu)/(\chi_b\gamma_D)$, if
    $1 - \chi_b\mu > 0$. It is steeper than aggregate supply exactly when $1 - \chi_b\mu > \kappa\chi_b\gamma_D$.

4. *Flexibility.* At $i_S = 0$, the output response

    $$|\partial\hat Y_S/\partial\hat D| = \chi_b/(1 - \chi_b(\mu + \kappa\gamma_D))$$

    is strictly increasing in $\kappa$.

*Proof.* With $\pi_L = 0$, substitute the two consumption functions and the income equation into $\hat Y_S = \chi_s\hat C^s_S + \chi_b\hat C^b_S$:

$$\hat Y_S = -\chi_s\sigma(i_S - \bar r) + \chi_b\mu\hat Y_S - \chi_s\omega^{-1}(i_S - \bar r) - \chi_b\hat D + \chi_b\gamma_D\pi_S - \chi_b\gamma_D\beta(i_S - \bar r),$$

which is part 1. Setting $i_S = 0$ and $\pi_S = \kappa\hat Y_S$ gives part 2; the sign statement follows because the denominator is positive. At $i_S = 0$, part 1 is
affine in $(\hat Y_S, \pi_S)$ with slope $(1 - \chi_b\mu)/(\chi_b\gamma_D)$, which gives part 3. Part 4 holds because the denominator decreases in $\kappa$ and stays positive. $\square$

The linear equations are taken from the source (its Section V), which derives them by linearizing a model with monopolistic competition, a
fraction of preset prices and labor choice; that derivation is not reproduced here. The source states part 4 (its paradox of flexibility) graphically.
The proofs are this page's own.

## Depends on

- [Borrower–saver endowment economy with a debt limit](borrower-saver-endowment-economy-with-a-debt-limit.md)

## Proof depends on

None.

## Sources

- G. B. Eggertsson and P. Krugman, "Debt, deleveraging, and the liquidity trap: a Fisher-Minsky-Koo approach", *Quarterly Journal of Economics* 127(3):1469–1513, 2012, <https://doi.org/10.1093/qje/qjs023>:
    - Section V, equations (2)–(3), footnotes 8–11 and Figure I (printed pp.1479–1486);
    - Section VI, Figures II–III (printed pp.1486–1488).
