# Strictly positive cooperativity of the Monod–Wyman–Changeux model

In the concerted Monod–Wyman–Changeux (MWC) model with $n \ge 2$ sites, positive allosteric constant $L > 0$, and distinct state affinities $c \ne 1$, the local Hill slope strictly exceeds $1$ at every positive free ligand concentration, ruling out negative cooperativity.

**Setting.** Consider the MWC model with $n \ge 2$ identical sites, $L > 0$, $K_R, K_T > 0$, $c = K_R / K_T > 0$, and dimensionless free ligand concentration $\alpha = x / K_R > 0$. Write the conformational weights and within-state site occupancies

$$w_R(\alpha) = \frac{(1+\alpha)^n}{(1+\alpha)^n + L(1+c\alpha)^n}, \qquad w_T(\alpha) = 1 - w_R(\alpha),$$

$$p_R^{\mathrm{site}}(\alpha) = \frac{\alpha}{1+\alpha}, \qquad p_T^{\mathrm{site}}(\alpha) = \frac{c\alpha}{1+c\alpha},$$

so that the fractional saturation is

$$Y(\alpha) = w_R(\alpha)\, p_R^{\mathrm{site}}(\alpha) + w_T(\alpha)\, p_T^{\mathrm{site}}(\alpha) \in (0, 1).$$

**Theorem (MWC positive cooperativity).** For every $n \ge 2$, $L > 0$, $c > 0$, and $\alpha > 0$, the local Hill slope $n_H(\alpha)$ obeys the exact identity

$$n_H(\alpha) = 1 + \frac{(n - 1)\,w_R(\alpha)\,w_T(\alpha)\,\bigl(p_R^{\mathrm{site}}(\alpha) - p_T^{\mathrm{site}}(\alpha)\bigr)^2}{Y(\alpha)\bigl(1 - Y(\alpha)\bigr)}.$$

Consequently, $n_H(\alpha) \ge 1$ everywhere, with strict inequality $n_H(\alpha) > 1$ for all $\alpha > 0$ whenever $c \ne 1$, and $n_H(\alpha) = 1$ identically when $c = 1$. In particular, the MWC model cannot exhibit negative cooperativity ($n_H < 1$).

## Depends on

- [Monod–Wyman–Changeux concerted allosteric model](mwc-concerted-allosteric-model.md)
- [Hill slope as a ratio of occupancy variances](hill-slope-as-variance-ratio.md)

## Proof depends on

- [Monod–Wyman–Changeux concerted allosteric model](mwc-concerted-allosteric-model.md)
- [Hill slope as a ratio of occupancy variances](hill-slope-as-variance-ratio.md)

## Sources

- J. Monod, J. Wyman, and J.-P. Changeux, "On the nature of allosteric transitions: A plausible model", *Journal of Molecular Biology* 12(1) (1965), 88–118, Sec. III. <https://doi.org/10.1016/S0022-2836(65)80285-6>
- M. M. Rubin and J.-P. Changeux, "On the nature of allosteric transitions: Implications of non-exclusive ligand binding", *Journal of Molecular Biology* 21(2) (1966), 265–274, Sec. 2. <https://doi.org/10.1016/0022-2836(66)90097-0>
