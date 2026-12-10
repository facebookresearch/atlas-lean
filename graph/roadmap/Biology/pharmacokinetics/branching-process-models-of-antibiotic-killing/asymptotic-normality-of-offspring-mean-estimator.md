# Asymptotic normality of the offspring mean estimator

Under $p_1 = 0$ and $n \ge 1$, inverting the expected total cell count recovers a weakly consistent, asymptotically normal estimator $\widehat m$ of any interior offspring mean $m \in (0, 2)$.

**Setting.** Fix a concentration $c \ge 0$, an integer generation $n \ge 1$, a fixed calibration constant $a \in \mathbb{R}$, and noise standard deviation $\sigma_\varepsilon > 0$. Assume $p_1 = 0$ and $m \in (0, 2)$, so that $p_2 = m/2 \in (0, 1)$, $p_0 = 1 - m/2 \in (0, 1)$, and $\mu_n(m) \in (1, 2^n)$ with $\mu_n'(m) > 0$ by [mean total cell count in the antibiotic-killing branching model](mean-total-cell-count-in-antibiotic-killing.md). Let $\widehat\mu_n$ and $\widehat m = \psi_n(\widehat\mu_n)$ be the Stage 1 and Stage 2 estimators from the [quantitative-PCR estimation procedure](qpcr-mic-estimation-procedure.md).

**Proposition.**

1. *Weak consistency.* As $x_0 \to \infty$ and $N \to \infty$, $\mathbb{P}\big(\widehat\mu_n \in (1, 2^n)\big) \to 1$ and $\widehat m \xrightarrow{\mathbb{P}} m$.
2. *Asymptotic normality.* Along any sequence of positive integers $x_0 = x_0(N)$ satisfying $\sqrt{N}/x_0(N) \to 0$ as $N \to \infty$,

    $$
    \frac{\mu_n'(m)}{\sigma_\varepsilon\,\mu_n(m)\log 2}\,\sqrt{N}(\widehat m - m) \xrightarrow{\mathcal{D}} N(0, 1),
    $$

    where $\log 2$ denotes the natural logarithm of $2$.

## Depends on

- [Two-type Galton–Watson model of antibiotic killing](two-type-galton-watson-antibiotic-killing-model.md)
- [Mean total cell count in the antibiotic-killing branching model](mean-total-cell-count-in-antibiotic-killing.md)
- [Quantitative-PCR estimation procedure for the minimal inhibitory concentration](qpcr-mic-estimation-procedure.md)

## Proof depends on

- [Mean total cell count in the antibiotic-killing branching model](mean-total-cell-count-in-antibiotic-killing.md)
- [Asymptotic normality of the total-count mean estimator](asymptotic-normality-of-total-count-mean-estimator.md)

## Remarks

The restriction $n \ge 1$ ensures $\mu_n'(m) \ge \frac{1}{2} > 0$ so that $\psi_n$ exists, and $m \in (0, 2)$ places $\mu_n(m)$ in the open domain $(1, 2^n)$ where $\psi_n$ is differentiable. The source states Proposition 2 as "$x_0 \to \infty$ and $N \to \infty$"; this page states asymptotic normality along sequences $x_0 = x_0(N)$ with $\sqrt{N}/x_0(N) \to 0$.

## Proof sketch

By [asymptotic normality of the total-count mean estimator](asymptotic-normality-of-total-count-mean-estimator.md), $\widehat\mu_n \xrightarrow{\mathbb{P}} \mu_n(m) \in (1, 2^n)$ and

$$
\sqrt{N}\big(\widehat\mu_n - \mu_n(m)\big) \xrightarrow{\mathcal{D}} N\big(0,\, (\sigma_\varepsilon \mu_n(m)\log 2)^2\big).
$$

Applying the delta method with $\psi_n$ and $\psi_n'(\mu_n(m)) = 1/\mu_n'(m)$ yields the limit for $\widehat m = \psi_n(\widehat\mu_n)$.

## Sources

- Anita Bogdanov, Péter Kevei, Máté Szalai and Dezső Virok, "Stochastic Modeling of In Vitro Bactericidal Potency", *Bulletin of Mathematical Biology* 84(1) (2022), 6, <https://doi.org/10.1007/s11538-021-00967-4>; section and proposition locators verified in the authors' manuscript arXiv:2104.11525v1 (2021), Section 3 (Proposition 2), <https://doi.org/10.48550/arXiv.2104.11525>.
