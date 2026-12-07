# Exponential variance and sample-complexity blow-up from the sign problem

In sign-reweighted QMC with $\pm 1$ signs, the relative standard error of the denominator estimate scales as $\langle S \rangle^{-1} M^{-1/2} = e^{\beta N \Delta f} M^{-1/2}$, requiring $M = \Omega(e^{2\beta N \Delta f})$ samples to resolve thermal observables.

In a sign-reweighted QMC ensemble with positive weights $|w(c)|$, signs $s(c) \in \{-1, +1\}$ (supported on $w(c) \ne 0$), average sign $\langle S \rangle = Z / Z_{\mathrm{bos}} = \exp(-\beta N \Delta f) \in (0, 1]$, and observable estimator $A(c)$ satisfying $\langle A \rangle_\beta = \mathbb{E}_{p_{\mathrm{bos}}}[A s] / \langle S \rangle$, let $C_1, \dots, C_M$ be $M \ge 1$ i.i.d. draws from $p_{\mathrm{bos}}$ and set $\widehat{S}_M := \frac{1}{M} \sum_{i=1}^M s(C_i)$.

1. (Exact relative error of the sign denominator) Since $s(C_i)^2 = 1$, $\operatorname{Var}_{p_{\mathrm{bos}}}(s) = 1 - \langle S \rangle^2$, and the relative standard error of $\widehat{S}_M$ is

$$
\frac{\sqrt{\operatorname{Var}(\widehat{S}_M)}}{\langle S \rangle} = \frac{\sqrt{1 - \langle S \rangle^2}}{\sqrt{M} \, \langle S \rangle} = \frac{\sqrt{e^{2\beta N \Delta f} - 1}}{\sqrt{M}}.
$$

2. (Exponential sample complexity) To achieve relative standard error at most $\varepsilon > 0$ on $\widehat{S}_M$, the required sample size is exactly

$$
M \ge \frac{e^{2 \beta N \Delta f} - 1}{\varepsilon^2} = \Omega\!\left(\varepsilon^{-2} e^{2 \beta N \Delta f}\right).
$$

For the ratio estimator $\widehat{A}_M = \frac{\sum_{i=1}^M A(C_i) s(C_i)}{\sum_{i=1}^M s(C_i)}$ of a bounded observable $A$, the delta-method asymptotic variance is $\sigma_A^2 / (M \langle S \rangle^2) = \sigma_A^2 e^{2\beta N \Delta f} / M$ where $\sigma_A^2 := \operatorname{Var}_{p_{\mathrm{bos}}}(A s - \langle A \rangle_\beta s)$; thus achieving absolute error $\varepsilon > 0$ requires $M = \Omega(\sigma_A^2 \varepsilon^{-2} e^{2\beta N \Delta f})$, growing exponentially in $N$ and $\beta$ whenever $\sigma_A^2 > 0$ and $\Delta f$ is uniformly bounded below by a positive constant.

## Proof sketch

Because $s(C_i) \in \{-1, +1\}$ are i.i.d. with mean $\langle S \rangle$ and $s(C_i)^2 = 1$, $\operatorname{Var}(\widehat{S}_M) = (1 - \langle S \rangle^2)/M$. Dividing the standard deviation by $\langle S \rangle = e^{-\beta N \Delta f}$ yields $\sqrt{e^{2\beta N \Delta f} - 1}/\sqrt{M}$, and setting this $\le \varepsilon$ gives the sample-complexity lower bound. For a general ratio estimator $\widehat{A}_M$, the delta-method asymptotic variance is $\operatorname{Var}_{p_{\mathrm{bos}}}(A s - \langle A \rangle_\beta s) / (M \langle S \rangle^2)$, carrying the same $\langle S \rangle^{-2} = e^{2\beta N \Delta f}$ blow-up.

## Depends on

- [QMC average sign and bosonic free-energy difference](qmc-average-sign-and-free-energy-difference.md)
- [Variance of importance sampling and the optimal proposal](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/variance-of-importance-sampling-and-the-optimal-proposal.md)

## Proof depends on

- [QMC average sign and bosonic free-energy difference](qmc-average-sign-and-free-energy-difference.md)
- [Variance of importance sampling and the optimal proposal](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/variance-of-importance-sampling-and-the-optimal-proposal.md)

## Sources

- M. Troyer and U.-J. Wiese, *Computational complexity and fundamental limitations to fermionic quantum Monte Carlo simulations*, Physical Review Letters 94(17) (2005), 170201, Eq. (8)–(9), [DOI:10.1103/PhysRevLett.94.170201](https://doi.org/10.1103/PhysRevLett.94.170201).
