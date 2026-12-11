# Asymptotic normality of the Hill-parameter and MIC estimators

Under the Hill concentration–response curve with $p_1 = 0$, the least-squares estimators $(\widehat\alpha, \widehat\beta)$ and the plug-in minimal inhibitory concentration estimator $\widehat\vartheta$ from quantitative-PCR measurements at $K \ge 2$ distinct positive concentrations are weakly consistent and asymptotically normal.

**Setting.** Work in the [two-type Galton–Watson model of antibiotic killing](two-type-galton-watson-antibiotic-killing-model.md) and the [quantitative-PCR estimation procedure](qpcr-mic-estimation-procedure.md). Fix an integer generation $n \ge 1$, parameters $\alpha > 0$ and $\beta > 0$, measurement-error standard deviation $\sigma_\varepsilon > 0$, a fixed calibration constant $a \in \mathbb{R}$, and $K \ge 2$ distinct positive concentrations $0 < c_1 < \dots < c_K$. Assume that at each concentration $c_i$, $p_1(c_i) = 0$ and $m(c_i) = 2/(1 + \alpha c_i^\beta)$, with independent replicate observations across replicates and across concentrations, and write $\vartheta = \alpha^{-1/\beta}$. Set $\ell_i = \log c_i$ (natural logarithm), $L_1 = \sum_{i=1}^K \ell_i$, $L_2 = \sum_{i=1}^K \ell_i^2$, and

$$
k_i = -\frac{2}{m(c_i)\big(2 - m(c_i)\big)}\,\frac{\sigma_\varepsilon\,\mu_n(m(c_i))\log 2}{\mu_n'(m(c_i))}, \qquad i = 1, \dots, K,
$$

where $\mu_n$ and $\mu_n'$ are given in [mean total cell count in the antibiotic-killing branching model](mean-total-cell-count-in-antibiotic-killing.md).

**Proposition.**

1. *Weak consistency.* As $x_0 \to \infty$ and $N \to \infty$, the domain events $\widehat m(c_i) \in (0, 2)$ ($i = 1, \dots, K$) and $\widehat\beta > 0$ hold with probability tending to $1$, and $\widehat\alpha \xrightarrow{\mathbb{P}} \alpha$, $\widehat\beta \xrightarrow{\mathbb{P}} \beta$, and $\widehat\vartheta \xrightarrow{\mathbb{P}} \vartheta$.
2. *Joint asymptotic normality of $(\widehat\alpha, \widehat\beta)$.* Along any sequence of positive integers $x_0 = x_0(N)$ satisfying $\sqrt{N}/x_0(N) \to 0$ as $N \to \infty$,

    $$
    \sqrt{N}(\widehat\alpha - \alpha,\ \widehat\beta - \beta) \xrightarrow{\mathcal{D}} N\!\left(0,\ \begin{pmatrix} \sigma_\alpha^2 & \sigma_{\alpha\beta} \\ \sigma_{\alpha\beta} & \sigma_\beta^2 \end{pmatrix}\right),
    $$

    where

    $$
    \sigma_\alpha^2 = \frac{\alpha^2}{(K L_2 - L_1^2)^2} \sum_{i=1}^K k_i^2 (L_2 - L_1 \ell_i)^2,
    $$

    $$
    \sigma_{\alpha\beta} = \frac{\alpha}{(K L_2 - L_1^2)^2} \sum_{i=1}^K k_i^2 (K\ell_i - L_1)(L_2 - L_1 \ell_i),
    $$

    $$
    \sigma_\beta^2 = \frac{1}{(K L_2 - L_1^2)^2} \sum_{i=1}^K k_i^2 (K\ell_i - L_1)^2.
    $$

3. *Asymptotic normality of $\widehat\vartheta$.* Under the same regime,

    $$
    \sqrt{N}(\widehat\vartheta - \vartheta) \xrightarrow{\mathcal{D}} N(0, \sigma_\vartheta^2),
    $$

    where

    $$
    \sigma_\vartheta^2 = \frac{\vartheta^2}{\beta^2 (K L_2 - L_1^2)^2} \sum_{i=1}^K k_i^2 \left(L_2 - L_1 \ell_i - \frac{\log\alpha}{\beta}(K\ell_i - L_1)\right)^2.
    $$

## Depends on

- [Two-type Galton–Watson model of antibiotic killing](two-type-galton-watson-antibiotic-killing-model.md)
- [Mean total cell count in the antibiotic-killing branching model](mean-total-cell-count-in-antibiotic-killing.md)
- [Quantitative-PCR estimation procedure for the minimal inhibitory concentration](qpcr-mic-estimation-procedure.md)

## Proof depends on

- [Mean total cell count in the antibiotic-killing branching model](mean-total-cell-count-in-antibiotic-killing.md)
- [Asymptotic normality of the offspring mean estimator](asymptotic-normality-of-offspring-mean-estimator.md)

## Remarks

The expression above for $\sigma_\vartheta^2$ multiplies $(\log\alpha)^2$ inside the square of the source's factored form

$$
\frac{\vartheta^2 (\log\alpha)^2}{\beta^2 (K L_2 - L_1^2)^2} \sum_{i=1}^K k_i^2 \left(\frac{L_2 - L_1 \ell_i}{\log\alpha} - \frac{K\ell_i - L_1}{\beta}\right)^2.
$$

This removes the $0/0$ singularity at $\alpha = 1$ ($\vartheta = 1$), where the delta-method derivative of $\vartheta(\alpha, \beta) = \exp(-\log\alpha / \beta)$ remains valid. The source states Proposition 3 as "$x_0 \to \infty$ and $N \to \infty$"; this page states asymptotic normality along sequences $x_0 = x_0(N)$ with $\sqrt{N}/x_0(N) \to 0$.

## Proof sketch

Because replicates at distinct concentrations are independent, [asymptotic normality of the offspring mean estimator](asymptotic-normality-of-offspring-mean-estimator.md) and the delta method applied to $m \mapsto \log(2/m - 1)$ give

$$
\sqrt{N}\big(f_i - \log(2/m(c_i) - 1)\big) \xrightarrow{\mathcal{D}} k_i \zeta_i
$$

jointly with independent standard normal $\zeta_1, \dots, \zeta_K$. Substituting into the linear least-squares expressions for $\widehat\beta$ and $\log\widehat\alpha$ and applying the delta method to $(\log\alpha, \beta) \mapsto (\alpha, \beta)$ and $(\log\alpha, \beta) \mapsto \exp(-\log\alpha/\beta)$ yields the stated covariance matrix and $\sigma_\vartheta^2$.

## Sources

- Anita Bogdanov, Péter Kevei, Máté Szalai and Dezső Virok, "Stochastic Modeling of In Vitro Bactericidal Potency", *Bulletin of Mathematical Biology* 84(1) (2022), 6, <https://doi.org/10.1007/s11538-021-00967-4>; section, proposition, and proof locators verified in the authors' manuscript arXiv:2104.11525v1 (2021), Section 4 (Proposition 3) and Appendix (Proof of Proposition 3), <https://doi.org/10.48550/arXiv.2104.11525>.
