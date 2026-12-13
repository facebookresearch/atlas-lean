# Moolgavkar–Venzon–Knudson (MVK) two-stage clonal expansion hazard theorem

This node covers the two-stage clonal expansion (TSCE) model of carcinogenesis of S. H. Moolgavkar, D. J. Venzon, and A. G. Knudson (1979, 1981) and its exact hazard function, derived by S. H. Moolgavkar, A. Dewanji, and D. J. Venzon (1988). A constant number $X$ of normal stem cells produce initiated cells as a Poisson process of rate $\nu_1 X$. Each initiated cell divides into two initiated cells at rate $\alpha > 0$, dies or differentiates at rate $\beta \ge 0$, and divides into one initiated and one malignant cell at rate $\mu > 0$. The probability $P(t)$ that a single initiated cell has produced no malignant cell by time $t$ solves the Kolmogorov backward Riccati equation $P' = \alpha P^2 + \beta - (\alpha + \beta + \mu) P$ with $P(0) = 1$, and the probability that no malignant cell has arisen by age $t$ is $S(t) = \exp\bigl(-\nu_1 X \int_0^t (1 - P(s))\,ds\bigr)$. Integrating the Riccati equation gives the exact cancer incidence hazard $h(t) = -S'(t)/S(t)$:

$$
h(t) = \frac{\nu_1 X\, \mu\, \bigl(e^{(B - A) t} - 1\bigr)}{B\, e^{(B - A) t} - A},
$$

where $A < 0 < B$ are the roots of $z^2 + (\alpha - \beta - \mu) z - \alpha\mu = 0$,

$$
A, B = \tfrac12\Bigl(-(\alpha - \beta - \mu) \mp \sqrt{(\alpha - \beta - \mu)^2 + 4\alpha\mu}\Bigr)
$$

(equivalently, $-A/\alpha$ and $-B/\alpha$ are the roots of $\alpha z^2 + (\beta - \alpha + \mu) z - \mu = 0$). The hazard starts at $h(0) = 0$ with slope $h'(0) = \nu_1 X \mu$ and increases to the plateau $\nu_1 X \mu / B$, in contrast to the unbounded Armitage–Doll power law.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the filtered Poisson / linear birth–death two-stage carcinogenesis process with constant rates $(\nu_1 X, \alpha, \beta, \mu)$.
2. Derivation of the Kolmogorov backward Riccati equation for the probability $P(t)$ that one initiated cell has no malignant descendant by time $t$, and its exact integration via the roots $A < 0 < B$.
3. Proof of the exact survival function $S(t)$ and hazard $h(t) = \nu_1 X \mu (e^{(B-A)t} - 1) / (B e^{(B-A)t} - A)$ (Moolgavkar, Dewanji, and Venzon, 1988), together with its initial slope $\nu_1 X \mu$ and its plateau $\nu_1 X \mu / B$.

## Sources

- S. H. Moolgavkar and D. J. Venzon, "Two-event models for carcinogenesis: incidence curves for childhood and adult tumors", *Mathematical Biosciences* 47 (1979), 55–77.
- S. H. Moolgavkar and A. G. Knudson, "Mutation and cancer: a model for human carcinogenesis", *Journal of the National Cancer Institute* 66 (1981), 1037–1052.
- S. H. Moolgavkar, A. Dewanji, and D. J. Venzon, "A stochastic two-stage model for cancer risk assessment. I. The hazard function and the probability of tumor", *Risk Analysis* 8 (1988), 383–392.
