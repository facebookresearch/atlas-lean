# Quantitative-PCR estimation procedure for the minimal inhibitory concentration

A four-stage statistical procedure estimates the total-count mean, the offspring mean under $p_1 = 0$, the Hill dose–response parameters $(\alpha, \beta)$, and the minimal inhibitory concentration $\vartheta$ from replicated quantitative-PCR cycle-threshold measurements.

**Observation model.** Fix integers $K \ge 2$, $N \ge 1$, $x_0 \ge 1$, and $n \ge 0$, distinct positive antibiotic concentrations $0 < c_1 < \dots < c_K$, a fixed calibration constant $a \in \mathbb{R}$, and noise standard deviation $\sigma_\varepsilon > 0$. For each concentration $c_i$ ($i = 1, \dots, K$) and replicate $j \in \{1, \dots, N\}$, let $Z_{n; c_i, x_0}^{(j)}$ be independent copies of the total cell count in the [two-type Galton–Watson model of antibiotic killing](two-type-galton-watson-antibiotic-killing-model.md) at concentration $c_i$, and let $\{\varepsilon_{j; c_i}\}$ be independent identically distributed $N(0, \sigma_\varepsilon^2)$ measurement errors independent of all branching processes. The observed cycle-threshold values are

$$
C_j(c_i, x_0) = a - \log_2 Z_{n; c_i, x_0}^{(j)} + \varepsilon_{j; c_i}.
$$

**Estimation stages.**

1. *Total-count mean estimator.* At any single concentration $c \ge 0$ and generation $n \ge 0$ (for arbitrary $(p_0, p_1, p_2)$), set

    $$
    \log_2 \widehat\mu_n(c) = a - \log_2 x_0 - \frac{1}{N} \sum_{j=1}^N C_j(c, x_0), \qquad \widehat\mu_n(c) = 2^{\log_2 \widehat\mu_n(c)} > 0.
    $$

2. *Offspring-mean estimator.* Assuming $n \ge 1$ and $p_1(c) = 0$, let $\psi_n : [1, 2^n] \to [0, 2]$ be the inverse of $\mu_n$ from [mean total cell count in the antibiotic-killing branching model](mean-total-cell-count-in-antibiotic-killing.md). On the event $\widehat\mu_n(c) \in [1, 2^n]$, define

    $$
    \widehat m(c) = \psi_n\big(\widehat\mu_n(c)\big).
    $$

3. *Log-linear least-squares estimators of $\alpha$ and $\beta$.* Write $\ell_i = \log c_i$ (natural logarithm), $L_1 = \sum_{i=1}^K \ell_i$, and $L_2 = \sum_{i=1}^K \ell_i^2$. Because $K \ge 2$ and the concentrations $c_i$ are strictly increasing, $K L_2 - L_1^2 > 0$ by the Cauchy–Schwarz inequality. On the event $\widehat m(c_i) \in (0, 2)$ for every $i = 1, \dots, K$ (equivalently $\widehat\mu_n(c_i) \in (1, 2^n)$ for every $i$), set $f_i = \log\big(2/\widehat m(c_i) - 1\big)$ and define

    $$
    \widehat\beta = \frac{K \sum_{i=1}^K f_i \ell_i - L_1 \sum_{i=1}^K f_i}{K L_2 - L_1^2}, \qquad \widehat\alpha = \exp\!\left(\frac{\sum_{i=1}^K f_i - \widehat\beta L_1}{K}\right).
    $$

4. *Plug-in MIC estimator.* On the event where Stage 3 is defined and $\widehat\beta > 0$, define

    $$
    \widehat\vartheta = \widehat\alpha^{-1/\widehat\beta}.
    $$

Outside the domain events stated in Stages 2–4, the corresponding estimators are left unspecified; the asymptotic propositions concern these events, whose probabilities tend to $1$.

## Depends on

- [Two-type Galton–Watson model of antibiotic killing](two-type-galton-watson-antibiotic-killing-model.md)
- [Mean total cell count in the antibiotic-killing branching model](mean-total-cell-count-in-antibiotic-killing.md)

## Proof depends on

None.

## Remarks

The source treats $a \in \mathbb{R}$ as an unknown experimental constant estimated separately in Section 6, while the asymptotic theory of Sections 3–4 uses the true value $a$ in Stage 1. The source uses natural logarithms ($\log$) in the linearization $\log(2/m(c) - 1) = \log\alpha + \beta \log c$ and base-$2$ logarithms ($\log_2$) in the quantitative-PCR cycle-threshold equation. Under $p_1 > 0$, $\mu_n$ depends on $p_0$ and $p_2$ separately and does not determine $m$ uniquely; hence Stages 2–4 impose $p_1 = 0$.

## Sources

- Anita Bogdanov, Péter Kevei, Máté Szalai and Dezső Virok, "Stochastic Modeling of In Vitro Bactericidal Potency", *Bulletin of Mathematical Biology* 84(1) (2022), 6, <https://doi.org/10.1007/s11538-021-00967-4>; section and equation locators verified in the authors' manuscript arXiv:2104.11525v1 (2021), Section 1 (Eq. (2)), Section 3, and Section 4 (Eqs. (8)–(9)), <https://doi.org/10.48550/arXiv.2104.11525>.
