# Mean, deviation, and variability of missed-dose protocols

Evaluating the general Markov moment formulas on the canonical missed-dose protocols gives exact closed-form expressions for the relative mean $\mu$, the relative root-mean-square deviation $\Delta$, and the variance and coefficient of variation $c_{\mathrm{v}}$ as functions of adherence $p$ and decay factor $\alpha$.

**Setting.** Work in the [nonadherent bolus dosing model and relative exposure](nonadherent-bolus-dosing-model-and-relative-exposure.md) with $\alpha \in (0, 1)$, $p \in (0, 1)$, and $b \ge 0$ for the boost protocol (whose specializations $b = 0, 1, \alpha, 1/2$ give the single, double, fractional, and $1.5$-dose protocols).

**Theorem.**

1. *Relative mean exposure $\mu = \mathbb{E}[Z]$.*

    $$
    \mu^{\mathrm{single}} = p, \qquad \mu^{\mathrm{double}} = p + p(1 - p), \qquad \mu^{\mathrm{boost}} = p + b p(1 - p),
    $$

    $$
    \mu^{\mathrm{triple}} = 3p - 3p^2 + p^3, \qquad \mu^{\mathrm{all}} = 1.
    $$

2. *Relative root-mean-square deviation $\Delta = \sqrt{\mathbb{E}[(Z - 1)^2]}$.* For the boost protocol ($b \ge 0$),

    $$
    \Delta^{\mathrm{boost}} = \sqrt{\frac{1 - p}{1 + \alpha}}\sqrt{1 + \alpha + p\Big(b^2 + 2\alpha^2 b p(1 + b - b p) - \alpha\big(b(b - 2p + 4) + 2\big)\Big)},
    $$

    which specializes at $b = 0$ and $b = 1$ to

    $$
    \Delta^{\mathrm{single}} = \sqrt{\frac{1 - p}{1 + \alpha}}\sqrt{1 - \alpha(2p - 1)},
    $$

    $$
    \Delta^{\mathrm{double}} = \sqrt{\frac{1 - p}{1 + \alpha}}\sqrt{1 + p + (1 - 7p + 2p^2)\alpha + 2p^2(2 - p)\alpha^2}.
    $$

    For the triple-dose and all-dose protocols,

    $$
    \Delta^{\mathrm{triple}} = \sqrt{\frac{1 - p}{1 + \alpha}}\Big[1 + 4p - 3p^2 + \alpha(1 - 14p + 11p^2 - 2p^3) + 2\alpha^2 p^2(1 + \alpha(1 - p))(p^2 - 3p + 3)\Big]^{1/2},
    $$

    $$
    \Delta^{\mathrm{all}} = \sqrt{\frac{1 - p}{1 + \alpha}}\sqrt{\frac{2(1 - \alpha)^2}{p\big(1 - \alpha(1 - p)\big)}}.
    $$

3. *Variance and coefficient of variation of the single- and double-dose protocols.*

    $$
    \mathrm{Var}(Z^{\mathrm{single}}) = \frac{1 - \alpha}{1 + \alpha}\,p(1 - p), \qquad c_{\mathrm{v}}^{\mathrm{single}} = \sqrt{\frac{1 - \alpha}{1 + \alpha}}\sqrt{\frac{1 - p}{p}},
    $$

    $$
    \mathrm{Var}(Z^{\mathrm{double}}) = \mathrm{Var}(Z^{\mathrm{single}})\big(4 - 3p + p^2 - 2p(2 - p)\alpha\big),
    $$

    $$
    c_{\mathrm{v}}^{\mathrm{double}} = \frac{c_{\mathrm{v}}^{\mathrm{single}}}{2 - p}\sqrt{4 - 3p + p^2 - 2p(2 - p)\alpha}.
    $$

## Depends on

- [Nonadherent bolus dosing model and relative exposure](nonadherent-bolus-dosing-model-and-relative-exposure.md)

## Proof depends on

- [Moments of relative exposure for Markov dosing protocols](moments-of-relative-exposure-for-markov-dosing-protocols.md)

## Remarks

Three formulas above correct slips in two corollaries of arXiv:2102.05442 using the source's own exact moments and definitions:

- In Corollary 5, arXiv:2102.05442 prints the standard deviations $\sqrt{\mathrm{Var}(Z)}$ rather than dividing by $\mathbb{E}[Z]$ as defined in Eq. (69). Dividing by $\mu^{\mathrm{single}} = p$ and $\mu^{\mathrm{double}} = p(2 - p)$ from Eqs. (64)–(65) gives $c_{\mathrm{v}}^{\mathrm{single}}$ and $c_{\mathrm{v}}^{\mathrm{double}}$ in part 3.
- In Corollary 6, arXiv:2102.05442 prints $1 - p(\alpha(1 - p))$ in the denominator of $\Delta^{\mathrm{all}}$. Using $\mathbb{E}[Z^{\mathrm{all}}] = 1$ and $\mathbb{E}[(Z^{\mathrm{all}})^2]$ from Eq. (68) in Eq. (19) gives

    $$
    \mathbb{E}[(Z^{\mathrm{all}} - 1)^2] = \mathbb{E}[(Z^{\mathrm{all}})^2] - 1 = \frac{2(1 - p)(1 - \alpha)^2}{p(1 + \alpha)\big(1 - \alpha(1 - p)\big)},
    $$

    yielding the denominator $p(1 - \alpha(1 - p))$ in part 2.

For the triple-dose protocol, $\mu^{\mathrm{triple}}$ follows from Eqs. (66)–(67) and $\Delta^{\mathrm{triple}}$ matches Corollary 6 (Eqs. (70)–(71)).

## Proof sketch

Apply [moments of relative exposure for Markov dosing protocols](moments-of-relative-exposure-for-markov-dosing-protocols.md) to the $m = 0$ (single), $m = 1$ (boost), $m = 2$ (triple), and consecutive-miss (all-dose) chains. For the boost protocol, solving the $4 \times 4$ linear system $(I - \alpha P^\top)u = v$ yields $\mathbb{E}[(Z^{\mathrm{boost}})^2]$ (source Eq. (65)); for the triple-dose protocol, solving the $8 \times 8$ system with Eqs. (66)–(67) yields $\mu^{\mathrm{triple}}$ and $\Delta^{\mathrm{triple}}$ (Eqs. (70)–(71)); for the all-dose protocol, evaluating the geometric series $\sum_{k \ge 0} (k + 1) r^k = (1 - r)^{-2}$ and $\sum_{k \ge 0} (k + 1)^2 (1 - p)^k = (2 - p)/p^3$ yields $\mathbb{E}[Z^{\mathrm{all}}] = 1$ and $\mathbb{E}[(Z^{\mathrm{all}})^2]$ (source Eq. (68)). Substituting $\mathbb{E}[Z]$ and $\mathbb{E}[Z^2]$ into $\Delta^2 = \mathbb{E}[Z^2] - 2\mathbb{E}[Z] + 1$, $\mathrm{Var}(Z) = \mathbb{E}[Z^2] - \mathbb{E}[Z]^2$, and $c_{\mathrm{v}} = \sqrt{\mathrm{Var}(Z)}/\mathbb{E}[Z]$ produces all formulas in parts 1–3.

## Sources

- Elijah D. Counterman and Sean D. Lawley, "What should patients do if they miss a dose of medication? A theoretical approach", *Journal of Pharmacokinetics and Pharmacodynamics* 48 (2021), 873–892, <https://doi.org/10.1007/s10928-021-09777-6>; theorem, corollary, and equation locators verified in the authors' manuscript arXiv:2102.05442 (2021), Section 2.1.5 (Theorem 1, Eqs. (21)–(22)), Appendix Section A.3 (Eqs. (64)–(68)), and Section A.4 (Corollaries 4–6 and Eqs. (69)–(71)), <https://doi.org/10.48550/arXiv.2102.05442>.
