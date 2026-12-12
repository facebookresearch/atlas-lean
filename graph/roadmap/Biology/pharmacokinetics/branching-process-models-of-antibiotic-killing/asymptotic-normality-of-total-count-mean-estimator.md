# Asymptotic normality of the total-count mean estimator

In the quantitative-PCR observation model for the two-type Galton–Watson process of antibiotic killing, the replicate-average estimator $\widehat\mu_n$ of the expected total cell count is weakly consistent and asymptotically normal under any offspring law $(p_0, p_1, p_2)$ along sequences with $\sqrt{N}/x_0(N) \to 0$.

**Setting.** Fix a concentration $c \ge 0$, an integer generation $n \ge 0$, arbitrary offspring probabilities $p_0, p_1, p_2 \ge 0$ with $p_0 + p_1 + p_2 = 1$, a fixed calibration constant $a \in \mathbb{R}$, and measurement-error standard deviation $\sigma_\varepsilon > 0$. Let $\mu_n = \mathbb{E} Z_{n, 1}$ be the expected total cell count from [mean total cell count in the antibiotic-killing branching model](mean-total-cell-count-in-antibiotic-killing.md), and let $\log_2 \widehat\mu_n$ and $\widehat\mu_n$ be the Stage 1 estimators from $N$ independent replicates with initial cell count $x_0$ in the [quantitative-PCR estimation procedure](qpcr-mic-estimation-procedure.md).

**Proposition.**

1. *Weak consistency.* As $x_0 \to \infty$ and $N \to \infty$,

    $$
    \log_2 \widehat\mu_n \xrightarrow{\mathbb{P}} \log_2 \mu_n, \qquad \widehat\mu_n \xrightarrow{\mathbb{P}} \mu_n.
    $$

2. *Asymptotic normality.* Along any sequence of positive integers $x_0 = x_0(N)$ satisfying $\sqrt{N}/x_0(N) \to 0$ as $N \to \infty$,

    $$
    \frac{\sqrt{N}}{\sigma_\varepsilon}\big(\log_2 \widehat\mu_n - \log_2 \mu_n\big) \xrightarrow{\mathcal{D}} N(0, 1)
    $$

    and

    $$
    \frac{\sqrt{N}(\widehat\mu_n - \mu_n)}{\sigma_\varepsilon\,\mu_n \log 2} \xrightarrow{\mathcal{D}} N(0, 1),
    $$

    where $\log 2$ denotes the natural logarithm of $2$.

## Depends on

- [Two-type Galton–Watson model of antibiotic killing](two-type-galton-watson-antibiotic-killing-model.md)
- [Mean total cell count in the antibiotic-killing branching model](mean-total-cell-count-in-antibiotic-killing.md)
- [Quantitative-PCR estimation procedure for the minimal inhibitory concentration](qpcr-mic-estimation-procedure.md)

## Proof depends on

- [Two-type Galton–Watson model of antibiotic killing](two-type-galton-watson-antibiotic-killing-model.md)
- [Mean total cell count in the antibiotic-killing branching model](mean-total-cell-count-in-antibiotic-killing.md)
- [Quantitative-PCR estimation procedure for the minimal inhibitory concentration](qpcr-mic-estimation-procedure.md)

## Remarks

The source states Proposition 1 as "$x_0 \to \infty$ and $N \to \infty$" after substituting the $x_0 \to \infty$ expansion of $\log_2 Z_{n; c, x_0}^{(j)}$ into the replicate mean; this page states asymptotic normality along sequences $x_0 = x_0(N)$ with $\sqrt{N}/x_0(N) \to 0$.

## Proof sketch

In the source's Section 3 argument, the strong law of large numbers and central limit theorem for $Z_{n; c, x_0}^{(j)}$ as $x_0 \to \infty$ reduce $\log_2 Z_{n; c, x_0}^{(j)}$ to $\log_2(x_0 \mu_n) + O_{\mathbb{P}}(x_0^{-1/2})$, leaving the i.i.d. centered Gaussian measurement errors $\varepsilon_{j; c}$ to govern the replicate mean $\log_2 \widehat\mu_n - \log_2 \mu_n$. Applying the delta method to $t \mapsto 2^t$ at $t = \log_2 \mu_n$ yields the limit for $\widehat\mu_n$.

## Sources

- Anita Bogdanov, Péter Kevei, Máté Szalai and Dezső Virok, "Stochastic Modeling of In Vitro Bactericidal Potency", *Bulletin of Mathematical Biology* 84(1) (2022), 6, <https://doi.org/10.1007/s11538-021-00967-4>; section and proposition locators verified in the authors' manuscript arXiv:2104.11525v1 (2021), Section 3 (Proposition 1), <https://doi.org/10.48550/arXiv.2104.11525>.
