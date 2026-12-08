# Half-life threshold comparing double-dose and single-dose deviation

In the nonadherent bolus dosing model, the double-dose catch-up protocol achieves strictly smaller relative root-mean-square deviation from perfect adherence than the single-dose protocol if and only if the per-interval survival fraction $\alpha$ exceeds an explicit adherence-dependent threshold $\alpha_{\mathrm{c}}(p) \in (1/5, 1/2)$.

**Setting.** Work in the [nonadherent bolus dosing model and relative exposure](nonadherent-bolus-dosing-model-and-relative-exposure.md) with $\alpha \in (0, 1)$ and $p \in (0, 1)$, and let $\Delta^{\mathrm{single}}$ and $\Delta^{\mathrm{double}}$ be the relative root-mean-square deviations of the single-dose and double-dose protocols.

**Proposition.** Define

$$
\alpha_{\mathrm{c}}(p) = \frac{2}{5 - 2p + \sqrt{25 - 36p + 12p^2}}.
$$

1. For every $p \in (0, 1)$, $25 - 36p + 12p^2 > 0$ and $\alpha_{\mathrm{c}}(p) \in (1/5, 1/2)$.
2. For every $p \in (0, 1)$ and $\alpha \in (0, 1)$,

    $$
    \Delta^{\mathrm{double}} < \Delta^{\mathrm{single}} \iff \alpha > \alpha_{\mathrm{c}}(p).
    $$

In particular, $\alpha > 1/2$ (equivalently, drug half-life $t_{\mathrm{half}} > \tau$; and by part 1 also $\alpha = 1/2$) guarantees $\Delta^{\mathrm{double}} < \Delta^{\mathrm{single}}$ for every $p \in (0, 1)$.

## Depends on

- [Nonadherent bolus dosing model and relative exposure](nonadherent-bolus-dosing-model-and-relative-exposure.md)

## Proof depends on

- [Mean, deviation, and variability of missed-dose protocols](exposure-statistics-of-single-and-double-dose-protocols-under-random-missed-doses.md)

## Proof sketch

By [mean, deviation, and variability of missed-dose protocols](exposure-statistics-of-single-and-double-dose-protocols-under-random-missed-doses.md),

$$
(\Delta^{\mathrm{double}})^2 - (\Delta^{\mathrm{single}})^2 = \frac{p(1 - p)}{1 + \alpha}\Big(1 - (5 - 2p)\alpha + 2p(2 - p)\alpha^2\Big).
$$

For $p \in (0, 1)$, the quadratic $Q(\alpha) = 2p(2 - p)\alpha^2 - (5 - 2p)\alpha + 1$ has positive leading coefficient, $Q(0) = 1 > 0$, $Q(1/5) > 0$, $Q(1/2) < 0$, and $Q(1) = -2(1 - p)(2 - p) < 0$. Hence $Q$ has one root $\alpha_{\mathrm{c}}(p) \in (1/5, 1/2)$ and its larger root lies strictly above $1$, so $Q(\alpha) < 0$ on $(0, 1)$ precisely when $\alpha > \alpha_{\mathrm{c}}(p)$.

## Sources

- Elijah D. Counterman and Sean D. Lawley, "What should patients do if they miss a dose of medication? A theoretical approach", *Journal of Pharmacokinetics and Pharmacodynamics* 48 (2021), 873–892, <https://doi.org/10.1007/s10928-021-09777-6>; section and equation locators verified in the authors' manuscript arXiv:2102.05442 (2021), Section 3.2 (Eq. (27) and surrounding discussion), <https://doi.org/10.48550/arXiv.2102.05442>.
