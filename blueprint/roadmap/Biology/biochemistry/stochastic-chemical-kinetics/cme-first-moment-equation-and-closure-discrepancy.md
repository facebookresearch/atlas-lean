# First-moment equation of the CME and bimolecular closure discrepancy

Under finite-moment regularity, the expectation of the CME state vector satisfies $\frac{d}{dt} \mathbb{E}[X(t)] = \sum_r \zeta_r \mathbb{E}[a_r(X(t))]$, which closes onto the deterministic mass-action ODE when all propensities are affine, whereas quadratic bimolecular propensities introduce an explicit variance and discreteness discrepancy.

**Setting.** Let $P(x, t)$ solve the chemical master equation on $\mathbb{N}^S$ for a finite reaction network $(S, \rho)$ with propensities $a_r$ and stoichiometric vectors $\zeta_r$. Assume sufficient moment summability on $[0, T]$ that termwise differentiation of $\mathbb{E}[X_s(t)] = \sum_{x \in \mathbb{N}^S} x_s P(x, t)$ and absolute reordering of $\sum_{x \in \mathbb{N}^S} x_s a_r(x) P(x, t)$ are valid for all $s \in S$, $r \in \rho$, and $t \in [0, T]$.

**Theorem (First-moment evolution and closure gap).**

1. **Exact mean ODE:** For every $t \in [0, T]$,

$$\frac{d}{dt} \mathbb{E}[X(t)] = \sum_{r \in \rho} \zeta_r\, \mathbb{E}[a_r(X(t))].$$

2. **Affine closure:** If every propensity $a_r(x)$ is affine in $x$ (zeroth-order and unimolecular reactions only), then $\mathbb{E}[a_r(X(t))] = a_r(\mathbb{E}[X(t)])$, so $\mu(t) = \mathbb{E}[X(t)]$ solves the deterministic reaction-rate ODE exactly.
3. **Bimolecular closure gap:** For a homodimerization propensity proportional to $X_i(X_i - 1)$ with finite second moment,

$$\mathbb{E}[X_i(X_i - 1)] - \bigl(\mathbb{E}[X_i]\bigr)^2 = \operatorname{Var}(X_i) - \mathbb{E}[X_i],$$

and for a heterodimerization propensity proportional to $X_i X_j$ ($i \ne j$),

$$\mathbb{E}[X_i X_j] - \mathbb{E}[X_i]\,\mathbb{E}[X_j] = \operatorname{Cov}(X_i, X_j).$$

Hence the mean of a nonlinear CME generally deviates from the deterministic mass-action trajectory whenever copy numbers are small or correlations are nonzero.

## Depends on

- [Chemical master equation for stochastic reaction networks](chemical-master-equation.md)
- [Mass-action vector field](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [Chemical master equation for stochastic reaction networks](chemical-master-equation.md)

## Sources

- D. T. Gillespie, "Stochastic Simulation of Chemical Kinetics", *Annual Review of Physical Chemistry* 58 (2007), 35–55, Sec. 2. <https://doi.org/10.1146/annurev.physchem.58.032806.104637>
- D. Schnoerr, G. Sanguinetti, and R. Grima, "Approximation and inference methods for stochastic biochemical kinetics—a tutorial review", *Journal of Physics A: Mathematical and Theoretical* 50(9) (2017), 093001, Sec. 2. <https://doi.org/10.1088/1751-8121/aa54d9>
- N. G. van Kampen, *Stochastic Processes in Physics and Chemistry*, 3rd ed., Elsevier (2007), Ch. V. <https://doi.org/10.1016/B978-0-444-52965-7.X5000-4>
