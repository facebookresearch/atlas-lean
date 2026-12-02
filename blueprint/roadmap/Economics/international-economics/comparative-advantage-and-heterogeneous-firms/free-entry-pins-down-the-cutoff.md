# Free entry pins down the cutoff in the Bernard–Redding–Schott model

In the [Bernard–Redding–Schott model](brs-model.md), consider a steady state with positive production in industry $i$, under autarky or under costless free trade, and assume $\int_0^\infty \varphi^{\sigma-1}g(\varphi)\,d\varphi < \infty$.

**Theorem.** The zero-profit cutoff $\varphi_i^*$ satisfies

$$\frac{f_i}{\delta}\int_{\varphi_i^*}^\infty \Bigl[\Bigl(\frac{\varphi}{\varphi_i^*}\Bigr)^{\sigma-1} - 1\Bigr] g(\varphi)\,d\varphi = f_{ei},$$

and this equation has exactly one solution. So the cutoff depends only on $f_i$, $f_{ei}$, $\delta$, $\sigma$ and $g$: neither on factor rewards nor on the trade regime.

**Proof.** In either regime revenue has the form $r_i(\varphi) = \kappa\varphi^{\sigma-1}$ for a constant $\kappa > 0$, and the zero-profit condition $r_i(\varphi_i^*) = \sigma f_i c_i$, with $c_i = w_S^{\beta_i}w_L^{1-\beta_i}$, gives $\pi_i(\varphi) = f_ic_i[(\varphi/\varphi_i^*)^{\sigma-1} - 1]$ for $\varphi \ge \varphi_i^*$. Hence

$$[1 - G(\varphi_i^*)]\bar\pi_i = \int_{\varphi_i^*}^\infty \pi_i \, dG = f_ic_iJ(\varphi_i^*),$$

with $J$ as on the page on the [unique survival cutoff](../heterogeneous-firms-and-selection/unique-survival-cutoff.md), and free entry becomes $f_iJ(\varphi_i^*)/\delta = f_{ei}$ after cancelling $c_i$. By that page, applied with $f = f_i$ and $f_E = \delta f_{ei}$, the equation $f_iJ(\varphi^*) = \delta f_{ei}$ has exactly one solution.

## Depends on

- [Bernard–Redding–Schott model of heterogeneous firms and factor abundance](brs-model.md)

## Proof depends on

- [Unique survival cutoff in the Melitz model](../heterogeneous-firms-and-selection/unique-survival-cutoff.md)

## Sources

- A. B. Bernard, S. J. Redding and P. K. Schott, "Comparative advantage and heterogeneous firms", *Review of Economic Studies* 74(1):31–66, 2007, <https://doi.org/10.1111/j.1467-937X.2007.00413.x>: Section 2.2, equations (8), (11)–(13) and the remark that (13) is monotonically decreasing in the cutoff and pins it down independently of factor rewards (the integrability assumption is the one under which the left side is finite; the source leaves it implicit). (Read in the published version.)
