# Microfoundations of the deleveraging model with endogenous output

The short-run system of [aggregate demand and supply after a deleveraging shock](aggregate-demand-and-supply-after-a-deleveraging-shock.md)
comes from the following economy.

**Households.** A mass $\chi_s$ of savers and $\chi_b = 1 - \chi_s$ of borrowers, $i \in \{s, b\}$, maximize
$\mathbb{E}_0\sum_t\beta(i)^t[u^i(C_t(i)) - v^i(h_t(i))]$. Here $C_t(i)$ is a Dixit–Stiglitz aggregate of a continuum of goods with elasticity $\theta > 1$,
with price index $P_t$, and $h_t(i)$ is hours. Each household earns wages $W_tP_th_t(i)$ and profits, pays lump-sum taxes $T_t(i)$ and trades one-period
nominal bonds $B_t(i)$, subject to the debt limit $(1 + r_t)B_t(i)/P_t \le D_t$. Demand for good $j$ is $c_t(j) = C_t(p_t(j)/P_t)^{-\theta}$.

**Firms.** A unit mass of firms produce $y_t(j) = h_t(j)$ and receive a proportional production subsidy $\tau$. A fraction $\lambda \in (0, 1)$ set prices freely each
period, and the rest set them one period in advance.

**Government.** It buys $G_t$ of the composite good, levies the lump-sum taxes, and sets $i_t$ by the Taylor rule of the linked page.

**Linearized conditions.** The source log-linearizes around the steady state in which borrowers are at the debt limit $\bar D$. Assume both types have the same
$\sigma = -u_c/(u_{cc}\bar Y)$ and $\omega = v_{hh}\bar h/v_h$. The labor-supply conditions are $\hat W_t = \omega\hat h^i_t + \sigma^{-1}\hat C^i_t$ for $i = s, b$, and the saver's Euler
equation is

$$\hat C^s_t = \mathbb{E}_t\hat C^s_{t+1} - \sigma(i_t - \mathbb{E}_t\pi_{t+1} - \bar r).$$

The aggregates are

$$\hat Y_t = \chi_s\hat h^s_t + \chi_b\hat h^b_t = \chi_s\hat C^s_t + \chi_b\hat C^b_t + \hat G_t,$$

the borrower's income is $\hat I^b_t = \hat W_t + \hat h^b_t$, and pricing gives
$\pi_t - \mathbb{E}_{t-1}\pi_t = \frac{\lambda}{1 - \lambda}\hat W_t$. Given these, with the short-run values $\hat C^s_S = -\sigma(i_S - \bar r)$:

1. $\hat W_t = (\omega + \sigma^{-1})\hat Y_t - \sigma^{-1}\hat G_t$.
2. It holds that

    $$\hat I^b_S = \mu\hat Y_S - \omega^{-1}\chi_b^{-1}\chi_s(i_S - \bar r) + \sigma^{-1}\bigl[\omega^{-1}\chi_b^{-1}\chi_s - 1\bigr]\hat G_S,$$

    with

    $$\mu = (1 + \omega^{-1})(\omega + \sigma^{-1}) - \sigma^{-1}\omega^{-1}\chi_b^{-1}.$$

3. It holds that

    $$\pi_t = \kappa\hat Y_t - \varphi\kappa\hat G_t + \mathbb{E}_{t-1}\pi_t ,$$

    where $\kappa = \frac{\lambda}{1 - \lambda}(\omega + \sigma^{-1})$ and $\varphi = \frac{1}{1 + \omega\sigma} \in (0, 1)$.

*Proof.*

1. Average the two labor-supply conditions with weights $\chi_s, \chi_b$:

$$\hat W_t = \omega\hat Y_t + \sigma^{-1}(\chi_s\hat C^s_t + \chi_b\hat C^b_t) = \omega\hat Y_t + \sigma^{-1}(\hat Y_t - \hat G_t).$$

2. From the borrower's condition, $\hat h^b_S = (\hat W_S - \sigma^{-1}\hat C^b_S)/\omega$, so

    $$\hat I^b_S = (1 + \omega^{-1})\hat W_S - \sigma^{-1}\omega^{-1}\hat C^b_S .$$

    Substitute part 1 and
   $\hat C^b_S = (\hat Y_S - \hat G_S - \chi_s\hat C^s_S)/\chi_b$ with $\hat C^s_S = -\sigma(i_S - \bar r)$, and collect terms:

   - the coefficient of $\hat Y_S$ is $\mu$;
   - the coefficient of $i_S - \bar r$ is $-\omega^{-1}\chi_b^{-1}\chi_s$;
   - the coefficient of $\hat G_S$ is

$$-(1 + \omega^{-1})\sigma^{-1} + \sigma^{-1}\omega^{-1}\chi_b^{-1} = \sigma^{-1}[\omega^{-1}(\chi_b^{-1} - 1) - 1].$$

3. Substitute part 1 into the pricing relation; $\varphi\kappa = \frac{\lambda}{1 - \lambda}\sigma^{-1}$ gives $\varphi = \sigma^{-1}/(\omega + \sigma^{-1})$. $\square$

The source states the economy and the linearized conditions in its Appendix A–D. The steady state and the linearization of the borrower's budget
constraint around it are in its Online Appendix and are taken as given here. Parts 1–3 are the source's equations of Sections V and VII;
the derivation of them from the linearized conditions is this page's own.

## Depends on

- [Borrower–saver endowment economy with a debt limit](borrower-saver-endowment-economy-with-a-debt-limit.md)

## Proof depends on

None.

## Sources

- G. B. Eggertsson and P. Krugman, "Debt, deleveraging, and the liquidity trap: a Fisher-Minsky-Koo approach", *Quarterly Journal of Economics* 127(3):1469–1513, 2012, <https://doi.org/10.1093/qje/qjs023>, Appendix, Sections A–D (printed pp.1506–1511).
