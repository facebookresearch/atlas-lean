# Mean and error of single- and double-dose oral regimens

Under i.i.d. Bernoulli adherence in the one-compartment oral model, the single-dose and double-dose protocols have closed-form perpetuity moments, relative mean concentrations, and relative root-mean-square errors decomposed around the perfect-adherence fluctuation $\varepsilon^{\mathrm{perf}}$.

**Setting.** Work in the [one-compartment oral nonadherence model](one-compartment-oral-nonadherence-model.md) with $k_a, k_e > 0$ ($k_a \neq k_e$), $\tau > 0$, $\alpha = e^{-k_e \tau}$, $\beta = e^{-k_a \tau}$, and i.i.d. $\mathrm{Bernoulli}(p)$ adherence $\{\xi_n\}_{n \in \mathbb{Z}}$ with $p \in (0, 1)$.

**Theorem.**

1. *Perpetuity moments (Corollary 3).* For the single-dose protocol, $\mathbb{E}[A^{\mathrm{single}}] = p/(1 - \alpha)$, $\mathbb{E}[B^{\mathrm{single}}] = p/(1 - \beta)$, and

    $$
    \mathbb{E}[A^{\mathrm{single}} B^{\mathrm{single}}] = \frac{p}{1 - \alpha\beta} + p^2\left(\frac{1}{(1 - \alpha)(1 - \beta)} - \frac{1}{1 - \alpha\beta}\right).
    $$

    For the double-dose protocol, $\mathbb{E}[A^{\mathrm{double}}] = (p + p(1 - p))/(1 - \alpha)$, $\mathbb{E}[B^{\mathrm{double}}] = (p + p(1 - p))/(1 - \beta)$, and

    $$
    \begin{aligned}
    \mathbb{E}[A^{\mathrm{double}} B^{\mathrm{double}}] &= \frac{4p}{1 - \alpha\beta} - p^2\left(\frac{2(\alpha + \beta) + 7}{1 - \alpha\beta} - \frac{4}{(1 - \alpha)(1 - \beta)}\right) \\
    &\quad + \frac{p^3\left(4\left(2 - \frac{1}{1 - \alpha} - \frac{1}{1 - \beta}\right) + 3(\alpha + \beta)\right)}{1 - \alpha\beta} \\
    &\quad - \frac{p^4\left(\alpha + \beta + 2 - \frac{1}{1 - \alpha} - \frac{1}{1 - \beta}\right)}{1 - \alpha\beta}.
    \end{aligned}
    $$

    For each protocol, $\mathbb{E}[A^2]$ (respectively $\mathbb{E}[B^2]$) is obtained from $\mathbb{E}[AB]$ by replacing $\beta$ by $\alpha$ (respectively $\alpha$ by $\beta$).

2. *Relative means and errors (Corollary 4).* Almost surely,

    $$
    \mu^{\mathrm{single}} = p < \mu^{\mathrm{double}} = p + p(1 - p).
    $$

    Define the perfect-adherence error $\varepsilon^{\mathrm{perf}}$ via $\coth(z) = (e^z + e^{-z})/(e^z - e^{-z})$ by

    $$
    (\varepsilon^{\mathrm{perf}})^2 = \frac{k_a k_e \tau\big(k_a \coth(k_e \tau / 2) - k_e \coth(k_a \tau / 2)\big)}{2(k_a^2 - k_e^2)} - 1.
    $$

    Then almost surely

    $$
    \varepsilon^{\mathrm{single}} = \sqrt{(\varepsilon^{\mathrm{perf}})^2 + \eta^{\mathrm{single}}}, \qquad \varepsilon^{\mathrm{double}} = \sqrt{(\varepsilon^{\mathrm{perf}})^2 + \eta^{\mathrm{double}}},
    $$

    where

    $$
    \begin{aligned}
    \eta^{\mathrm{single}} &= (1 - p)\frac{k_a^2\left(4 - k_e \tau\left(\frac{4}{e^{k_e \tau} - 1} + 1\right)\right) + \frac{k_a k_e^2 \tau(e^{k_a \tau} + 3)}{e^{k_a \tau} - 1} - 4 k_e^2}{2(k_a^2 - k_e^2)} \\
    &\quad + (1 - p)^2 \frac{k_a k_e \tau\big(k_a e^{k_a \tau} - k_a - k_e e^{k_e \tau} + k_e\big)}{(k_a^2 - k_e^2)(e^{k_a \tau} - 1)(e^{k_e \tau} - 1)},
    \end{aligned}
    $$

    and

    $$
    \eta^{\mathrm{double}} = (1 - p) h_1 + (1 - p)^2 h_2 + (1 - p)^3 h_3 + (1 - p)^4 h_4
    $$

    with

    $$
    h_1 = \frac{k_a k_e \tau\big(k_a(1 - e^{-k_e \tau}) - k_e(1 - e^{-k_a \tau})\big)}{k_a^2 - k_e^2},
    $$

    $$
    h_3 = \frac{k_a k_e \tau\big(k_a e^{-k_e \tau} - k_e e^{-k_a \tau}\big)}{k_a^2 - k_e^2},
    $$

    $$
    h_4 = \frac{k_a k_e \tau e^{-\tau(k_a + k_e)}\big(k_a e^{2 k_a \tau} - k_a e^{k_a \tau} + k_e e^{k_e \tau} - k_e e^{2 k_e \tau}\big)}{(k_a^2 - k_e^2)(e^{k_a \tau} - 1)(e^{k_e \tau} - 1)},
    $$

    $$
    h_2 = \frac{h_2^{\mathrm{num}}}{2(k_a^2 - k_e^2)(e^{k_a \tau} - 1)(e^{k_e \tau} - 1)},
    $$

    $$
    \begin{aligned}
    h_2^{\mathrm{num}} &= e^{-\tau(k_a + k_e)}\Big[2 k_a^2 k_e \tau e^{k_a \tau}(1 - e^{k_a \tau}) - 2 k_a k_e^2 \tau e^{k_e \tau}(1 - e^{k_e \tau}) \\
    &\quad + e^{\tau(k_a + 2 k_e)}\big(k_a(k_e \tau(3 k_a - k_e) - 4 k_a) + 4 k_e^2\big) \\
    &\quad + e^{\tau(2 k_a + k_e)}\big(k_a(k_e \tau(k_a - 3 k_e) - 4 k_a) + 4 k_e^2\big) \\
    &\quad - (k_a - k_e) e^{\tau(k_a + k_e)}\big(k_a k_e \tau - 4(k_a + k_e)\big) \\
    &\quad - (k_a - k_e) e^{2\tau(k_a + k_e)}\big(3 k_a k_e \tau - 4(k_a + k_e)\big)\Big].
    \end{aligned}
    $$

## Depends on

- [One-compartment oral nonadherence model](one-compartment-oral-nonadherence-model.md)

## Proof depends on

- [Large-time drug concentration under random nonadherence](large-time-drug-concentration-under-random-nonadherence.md)
- [First and second moments of oral nonadherence concentration](first-and-second-moments-of-oral-nonadherence-concentration.md)

## Remarks

The excess term $\eta^{\mathrm{single}}$ need not be nonnegative: as $p \to 0$, $\varepsilon^{\mathrm{single}} \to 1$, so $\eta^{\mathrm{single}} \to 1 - (\varepsilon^{\mathrm{perf}})^2$, which is negative whenever $\varepsilon^{\mathrm{perf}} > 1$.

## Proof sketch

Apply [first and second moments of oral nonadherence concentration](first-and-second-moments-of-oral-nonadherence-concentration.md) to the i.i.d. single-dose ($2 \times 2$) and double-dose ($4 \times 4$) transition matrices to obtain part 1. Substitute $\mathbb{E}[A]$, $\mathbb{E}[B]$, $\mathbb{E}[A^2]$, $\mathbb{E}[AB]$, and $\mathbb{E}[B^2]$ into the ensemble integrals for $\mu$ and $\varepsilon$ from [large-time drug concentration under random nonadherence](large-time-drug-concentration-under-random-nonadherence.md), integrate the exponential terms over $t \in [0, \tau]$, and group powers of $(1 - p)$ to obtain part 2.

## Sources

- Elijah D. Counterman and Sean D. Lawley, "Designing Drug Regimens that Mitigate Nonadherence", *Bulletin of Mathematical Biology* 84(1) (2022), 20, <https://doi.org/10.1007/s11538-021-00976-3>; corollary and equation locators verified in the authors' manuscript arXiv:2108.08358 (2021), Section 3.3 (Corollaries 3–4, Eqs. (37)–(39)), <https://doi.org/10.48550/arXiv.2108.08358>.
