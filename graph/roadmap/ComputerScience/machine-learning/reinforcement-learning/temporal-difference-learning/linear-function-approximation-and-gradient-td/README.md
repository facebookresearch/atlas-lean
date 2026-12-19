# Temporal-difference learning with linear function approximation

Convergence and divergence of temporal-difference learning with linear features: the Tsitsiklis-Van Roy projected fixed point, Baird's off-policy counterexample, gradient-TD methods, and finite-time error bounds.

GTD2 and TDC use an auxiliary vector $w$ to estimate $C^{-1}\mathbb E[\delta(\theta)\phi]$
for a fixed value parameter $\theta$. Here $\delta(\theta)$ is the one-step TD error,
$\phi$ is the feature vector of the starting state and $C=\mathbb E[\phi\phi^\top]$ is
assumed nonsingular. The convergence results use proportional step sizes for GTD2
and a faster step schedule for $w$ than for $\theta$ in TDC.

- [Baird's counterexample: divergence of off-policy TD with linear features](baird-counterexample-off-policy-divergence.md)
- [Off-policy sampling for linear temporal-difference learning](off-policy-linear-td-sampling.md)
- [Mean-square projected Bellman error](mean-square-projected-bellman-error.md)
- [Quadratic form of the mean-square projected Bellman error](projected-bellman-error-quadratic-form.md)
- [GTD2 update](gtd2-update.md)
- [TD update with gradient correction](td-with-gradient-correction-update.md)
- [Almost sure convergence of GTD2](almost-sure-convergence-of-gtd2.md)
- [Two-timescale convergence of TDC](two-timescale-convergence-of-tdc.md)
- [Convergence of TD(lambda) with linear function approximation](td-lambda-with-linear-function-approximation.md)
- [Finite-time error bounds for TD learning with linear function approximation](finite-time-analysis-of-linear-td.md)

## Sources

- For the auxiliary estimate and step sizes: R. S. Sutton, H. R. Maei, D. Precup, S. Bhatnagar, D. Silver, C. Szepesvári and E. Wiewiora, [*Fast Gradient-Descent Methods for Temporal-Difference Learning with Linear Function Approximation*](https://icml.cc/2009/papers/546.pdf), ICML 2009, conference PDF, §4, (7) through (10), and §§5 and 6, Theorems 1 and 2. [ACM proceedings edition](https://doi.org/10.1145/1553374.1553501), pp. 993-1000 (not read; unverified).
