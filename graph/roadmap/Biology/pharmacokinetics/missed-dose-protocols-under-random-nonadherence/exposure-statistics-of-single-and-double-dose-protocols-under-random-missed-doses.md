# Mean, deviation, and variability of missed-dose protocols

Evaluating the general Markov moment formulas on the canonical missed-dose protocols gives exact closed-form expressions for the relative mean $\mu$, the second moments, the relative root-mean-square deviation $\Delta$, and the single-dose variance and coefficient of variation $c_{\mathrm{v}}$ as functions of adherence $p$ and decay factor $\alpha$.

**Setting.** Work in the [nonadherent bolus dosing model and relative exposure](nonadherent-bolus-dosing-model-and-relative-exposure.md) with $\alpha \in (0, 1)$, $p \in (0, 1)$, and $b \ge 0$ for the boost protocol (whose specializations $b = 0, 1, \alpha, 1/2$ give the single, double, fractional, and $1.5$-dose protocols).

**Theorem.**

1. *Relative mean exposure $\mu = \mathbb{E}[Z]$.*

    $$
    \mu^{\mathrm{single}} = p, \qquad \mu^{\mathrm{double}} = p + p(1 - p), \qquad \mu^{\mathrm{boost}} = p + b p(1 - p),
    $$

    $$
    \mu^{\mathrm{triple}} = 3p - 3p^2 + p^3, \qquad \mu^{\mathrm{all}} = 1.
    $$

2. *Second moments for boost and all-dose protocols.*

    $$
    \begin{aligned}
    \mathbb{E}[(Z^{\mathrm{boost}})^2] &= \frac{p}{1 + \alpha}\Big[b^2(p - 1)\big(\alpha + 2\alpha^2(p - 1)p - 1\big) \\
    &\quad + 2b(1 - p)\big(\alpha(\alpha p + p - 1) + 1\big) + \alpha(2p - 1) + 1\Big],
    \end{aligned}
    $$

    $$
    \mathbb{E}[(Z^{\mathrm{all}})^2] = \frac{\alpha^2(2 - p)(1 - p) + \alpha\big(p(p + 4) - 4\big) - p + 2}{p(1 + \alpha)\big(1 - \alpha(1 - p)\big)}.
    $$

3. *Relative root-mean-square deviation $\Delta = \sqrt{\mathbb{E}[(Z - 1)^2]}$.* For the boost protocol ($b \ge 0$),

    $$
    \Delta^{\mathrm{boost}} = \sqrt{\frac{1 - p}{1 + \alpha}}\sqrt{\alpha + p\Big(b^2 + 2\alpha^2 b p(1 + b - b p) - \alpha\big(b(b - 2p + 4) + 2\big)\Big) + 1},
    $$

    which specializes at $b = 0$ and $b = 1$ to

    $$
    \Delta^{\mathrm{single}} = \sqrt{\frac{1 - p}{1 + \alpha}}\sqrt{1 - \alpha(2p - 1)},
    $$

    $$
    \Delta^{\mathrm{double}} = \sqrt{\frac{1 - p}{1 + \alpha}}\sqrt{1 + p + (1 - 7p + 2p^2)\alpha + 2p^2(2 - p)\alpha^2}.
    $$

    For the triple-dose protocol,

    $$
    \begin{aligned}
    \Delta^{\mathrm{triple}} &= \sqrt{\frac{1 - p}{1 + \alpha}}\Big[1 - 3p^2 + 4p + 2\alpha^3(1 - p)p^2\big((p - 3)p + 3\big) \\
    &\quad + 2\alpha^2 p^2\big((p - 3)p + 3\big) + \alpha(1 - 2p^3 + 11p^2 - 14p)\Big]^{1/2}.
    \end{aligned}
    $$

4. *Single-dose variance and coefficient of variation.*

    $$
    \mathrm{Var}(Z^{\mathrm{single}}) = \frac{1 - \alpha}{1 + \alpha}\,p(1 - p), \qquad c_{\mathrm{v}}^{\mathrm{single}} = \sqrt{\frac{1 - \alpha}{1 + \alpha}}\sqrt{\frac{1 - p}{p}}.
    $$

## Depends on

- [Nonadherent bolus dosing model and relative exposure](nonadherent-bolus-dosing-model-and-relative-exposure.md)

## Proof depends on

- [Moments of relative exposure for Markov dosing protocols](moments-of-relative-exposure-for-markov-dosing-protocols.md)

## Remarks

The single-dose coefficient of variation in part 4 uses the source's definition $c_{\mathrm{v}} = \sqrt{\mathrm{Var}(Z)}/\mathbb{E}[Z]$ (Eq. (69)) with $\mathbb{E}[Z^{\mathrm{single}}] = p$ and $\mathrm{Var}(Z^{\mathrm{single}})$ from Eq. (64), whereas arXiv Corollary 5 (published Corollary 2) prints $\sqrt{\frac{1 - \alpha}{1 + \alpha}}\sqrt{p(1 - p)}$. The published journal article numbers the appendix corollaries Corollaries 1–3 (corresponding to arXiv Corollaries 4–6) with the same equation numbering.

## Proof sketch

Apply [moments of relative exposure for Markov dosing protocols](moments-of-relative-exposure-for-markov-dosing-protocols.md) to the $m = 0$ (single), $m = 1$ (boost), $m = 2$ (triple), and consecutive-miss (all-dose) chains. Solving the $4 \times 4$ linear system $(I - \alpha P^\top)u = v$ yields $\mathbb{E}[(Z^{\mathrm{boost}})^2]$ (source Eq. (65), specializing at $b = 0$ to Eq. (64) and at $b = 1$ to the double-dose moments); solving the $8 \times 8$ system with Eqs. (66)–(67) yields $\mu^{\mathrm{triple}}$ and $\Delta^{\mathrm{triple}}$ (Eqs. (70)–(71)); evaluating the geometric series $\sum_{k \ge 0} (k + 1) r^k = (1 - r)^{-2}$ and $\sum_{k \ge 0} (k + 1)^2 (1 - p)^k = (2 - p)/p^3$ yields $\mathbb{E}[Z^{\mathrm{all}}] = 1$ and $\mathbb{E}[(Z^{\mathrm{all}})^2]$ (Eq. (68)). Substituting $\mathbb{E}[Z]$ and $\mathbb{E}[Z^2]$ into $\Delta^2 = \mathbb{E}[Z^2] - 2\mathbb{E}[Z] + 1$, $\mathrm{Var}(Z) = \mathbb{E}[Z^2] - \mathbb{E}[Z]^2$, and $c_{\mathrm{v}} = \sqrt{\mathrm{Var}(Z)}/\mathbb{E}[Z]$ gives parts 1–4.

## Sources

- Elijah D. Counterman and Sean D. Lawley, "What should patients do if they miss a dose of medication? A theoretical approach", *Journal of Pharmacokinetics and Pharmacodynamics* 48 (2021), 873–892, <https://doi.org/10.1007/s10928-021-09777-6> (Section 2.1.5 Theorem 1, Appendix Sections A.3–A.4 Corollaries 1–3); equation locators verified in the authors' manuscript arXiv:2102.05442 (2021), Section 2.1.5 (Theorem 1, Eqs. (21)–(22)), Appendix Section A.3 (Eqs. (64)–(68)), and Section A.4 (Corollaries 4–6 and Eqs. (69)–(71)), <https://doi.org/10.48550/arXiv.2102.05442>.
