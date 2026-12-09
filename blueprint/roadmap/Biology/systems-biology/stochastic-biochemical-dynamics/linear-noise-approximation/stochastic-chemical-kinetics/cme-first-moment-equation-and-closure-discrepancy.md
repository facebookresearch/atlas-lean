# First-moment equation of the CME and bimolecular closure discrepancy

Under a finite first moment and a uniform summability condition, the expectation of the CME state vector satisfies $\frac{d}{dt} \mathbb{E}[X(t)] = \sum_r \zeta_r \mathbb{E}[a_r(X(t))]$, which closes onto the deterministic mass-action ODE when all propensities are affine, whereas quadratic bimolecular propensities introduce an explicit variance and discreteness discrepancy.

**Setting.** Let $P(x, t)$ solve the chemical master equation on $\mathbb{N}^S$ for a finite reaction network $(S, \rho)$ with propensities $a_r$ and stoichiometric vectors $\zeta_r$. Assume that $\sum_{x} \lVert x \rVert P(x, 0) < \infty$ and that the series $\sum_{x \in \mathbb{N}^S} (1 + \lVert x \rVert) \sum_{r \in \rho} a_r(x) P(x, t)$ converges uniformly in $t \in [0, T]$.

**Theorem (First-moment evolution and closure gap).**

1. **Exact mean ODE:** For every $t \in [0, T]$,

$$\frac{d}{dt} \mathbb{E}[X(t)] = \sum_{r \in \rho} \zeta_r\, \mathbb{E}[a_r(X(t))].$$

2. **Affine closure:** If every propensity $a_r(x)$ is affine in $x$ (zeroth-order and unimolecular reactions only), then $\mathbb{E}[a_r(X(t))] = a_r(\mathbb{E}[X(t)])$, so $\mu(t) = \mathbb{E}[X(t)]$ solves the deterministic reaction-rate ODE exactly.
3. **Bimolecular closure gap:** For a homodimerization propensity proportional to $X_i(X_i - 1)$ with finite second moment,

$$\mathbb{E}[X_i(X_i - 1)] - \bigl(\mathbb{E}[X_i]\bigr)^2 = \operatorname{Var}(X_i) - \mathbb{E}[X_i],$$

and for a heterodimerization propensity proportional to $X_i X_j$ ($i \ne j$),

$$\mathbb{E}[X_i X_j] - \mathbb{E}[X_i]\,\mathbb{E}[X_j] = \operatorname{Cov}(X_i, X_j).$$

So if these gaps vanish at time $t$, the mean equation agrees there with the mass-action vector field; for example, the homodimer gap is zero when $X_i(t)$ is Poisson.

## Depends on

- [Chemical master equation for stochastic reaction networks](chemical-master-equation.md)
- [Mass-action vector field](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [Chemical master equation for stochastic reaction networks](chemical-master-equation.md)

## Sources

- D. T. Gillespie, "Stochastic Simulation of Chemical Kinetics", *Annual Review of Physical Chemistry* 58 (2007), 35–55, Sec. 2. <https://doi.org/10.1146/annurev.physchem.58.032806.104637>
- D. Schnoerr, G. Sanguinetti, and R. Grima, "Approximation and inference methods for stochastic biochemical kinetics—a tutorial review", *Journal of Physics A: Mathematical and Theoretical* 50(9) (2017), 093001, Sec. 3.2.2 (numbering of arXiv:1608.06582). <https://doi.org/10.1088/1751-8121/aa54d9>
- N. G. van Kampen, *Stochastic Processes in Physics and Chemistry*, 3rd ed., Elsevier (2007), Ch. V. <https://doi.org/10.1016/B978-0-444-52965-7.X5000-4>
