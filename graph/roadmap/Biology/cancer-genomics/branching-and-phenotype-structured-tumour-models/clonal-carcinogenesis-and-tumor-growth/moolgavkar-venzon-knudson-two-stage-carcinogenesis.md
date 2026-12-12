# Moolgavkar–Venzon–Knudson (MVK) two-stage clonal expansion hazard theorem

This node covers the exact stochastic hazard theorem of S. H. Moolgavkar, D. J. Venzon, and A. G. Knudson (1979, 1981, 1988) for two-stage clonal expansion (TSCE) carcinogenesis. Suppose $X(t)$ normal stem cells mutate at rate $\nu_1$ per cell into initiated cells, each initiated cell undergoes a linear birth–death branching process with division rate $\alpha > 0$, death/differentiation rate $\beta \ge 0$, and second-hit malignant transformation rate $\mu > 0$ (producing a malignant cell). Let $S(t)$ be the probability that no malignant cell has arisen by age $t$, and $h(t) = -S'(t)/S(t)$ the cancer incidence hazard function. Solving the Kolmogorov backward Riccati ODE for the generating function of initiated clones yields the exact closed-form constant-parameter hazard function:

$$
h(t) = \frac{\nu_1 X\, \mu\, \bigl(e^{(B - A) t} - 1\bigr)}{B\, e^{(B - A) t} - A},
$$

where $A < 0 < B$ are the two roots of the characteristic quadratic $\alpha z^2 + (\beta - \alpha + \mu) z - \mu = 0$ (specifically $A, B = \frac{1}{2\alpha}\bigl(-(\alpha - \beta - \mu) \mp \sqrt{(\alpha - \beta - \mu)^2 + 4\alpha\mu}\bigr)$), proving that incidence grows initially like a power law before saturating asymptotically to the plateau $\nu_1 X \mu / B$ (in contrast to the unbounded Armitage–Doll power law).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the filtered Poisson / linear birth–death two-stage carcinogenesis process with rates $(\nu_1 X, \alpha, \beta, \mu)$.
2. Derivation of the Kolmogorov backward Riccati equation for the probability generating function $\Psi(y, z; t)$ of a single initiated cell and exact integration via roots $A < 0 < B$.
3. Proof of the exact MVK survival function $S(t)$ and hazard rate $h(t) = \nu_1 X \mu (e^{(B-A)t} - 1) / (B e^{(B-A)t} - A)$, together with its small-$t$ linear/quadratic expansion and large-$t$ asymptote.

## Sources

- S. H. Moolgavkar and D. J. Venzon, "Two-event models for carcinogenesis: incidence curves for childhood and adult tumors", *Mathematical Biosciences* 47 (1979), 55–77.
- S. H. Moolgavkar and A. G. Knudson, "Mutation and cancer: a model for human carcinogenesis", *Journal of the National Cancer Institute* 66 (1981), 1037–1052.
- S. H. Moolgavkar, A. Dewanji, and D. J. Venzon, "A stochastic two-stage model for cancer risk assessment. I. The hazard function and the probability of tumor", *Risk Analysis* 8 (1988), 383–392.
