# Amit–Gutfreund–Sompolinsky thermodynamic storage capacity of the Hopfield network

In the linear-load regime $p = \alpha N$ of the Hebbian Hopfield network at zero temperature, the Amit–Gutfreund–Sompolinsky replica-symmetric mean-field equations predict retrieval states with macroscopic overlap up to critical capacity $\alpha_c \approx 0.1379$.

**Theorem (mean-field characterization and rigorous sub-critical regime).** Consider the $N$-spin Hebbian Hopfield network storing $p = \lfloor \alpha N \rfloor$ i.i.d. uniform patterns $\xi^{(\mu)} \in \{-1, +1\}^N$ at inverse temperature $\beta > 0$ with Hamiltonian $H_N(s) = -\frac{1}{2N}\sum_{\mu=1}^p (\xi^{(\mu)} \cdot s)^2$. In the zero-temperature limit $\beta \to \infty$, let $m \in (0, 1]$ denote the macroscopic overlap with a condensed pattern, $r > 0$ the mean-square overlap with the $p - 1$ uncondensed patterns, and $y = m / \sqrt{2\alpha r}$ the effective signal-to-noise ratio. The replica-symmetric saddle-point equations reduce to

$$
m = \operatorname{erf}(y), \qquad \sqrt{2\alpha} = \frac{\operatorname{erf}(y) - \frac{2}{\sqrt{\pi}}\, y\, e^{-y^2}}{y}
$$

(with $r = (1 - C)^{-2}$ and $C = (2 y / (\sqrt{\pi}\, m)) e^{-y^2} < 1$). Nontrivial retrieval solutions ($m > 0$) exist for $0 < \alpha \le \alpha_c^{\mathrm{RS}} \approx 0.1379$ (attained at $y_c \approx 1.5112$, where $m$ drops discontinuously from $m_c = \operatorname{erf}(y_c) \approx 0.9674$ to $0$), contrasting with the error-free exact per-pattern retrieval threshold $p \sim N / (2\ln N)$ (and $N / (4\ln N)$ for simultaneous stability of all $p$ patterns) and with Talagrand's (1998) rigorous proof that for sufficiently small $\alpha > 0$ and large $\beta$, the Gibbs measure concentrates asymptotically on a positive-overlap neighborhood of each stored pattern.

## Depends on

- [Binary Hopfield associative memory network and Lyapunov energy](binary-hopfield-network-and-energy.md)
- [Retrieval below the capacity thresholds of the Hopfield associative memory](../mceliece-posner-rodemich-venkatesh-capacity-of-the-hopfield-associativ.md)
- [Spin–pattern correlation $\xi^{(\mu)} \cdot s$](../../../../ComputerScience/machine-learning/generalization-bounds-and-concentration/rademacher-complexity/sign-corr.md)
- [Finite-temperature Gibbs probability of a spin configuration](../../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/boltzmann-prob.md)
- [Gauss error function](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/erf.md)

## Proof depends on

- [Binary Hopfield associative memory network and Lyapunov energy](binary-hopfield-network-and-energy.md)
- [Retrieval below the capacity thresholds of the Hopfield associative memory](../mceliece-posner-rodemich-venkatesh-capacity-of-the-hopfield-associativ.md)
- [Partition function of a finite system](../../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md)
- [Gaussian integral](../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Factorization of the exponential spin sum into hyperbolic cosines](../../../../ComputerScience/machine-learning/generalization-bounds-and-concentration/rademacher-complexity/sum-exp-sign-corr.md)
- [Error function as a rescaled standard normal distribution function](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/erf-eq-two-mul-cdf-sub-one.md)
- [Limit of the error function at positive infinity](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/tendsto-erf-at-top.md)

## Expansion

1. The Hubbard–Stratonovich representation of the finite-temperature Hopfield partition function with pattern overlaps $m_\mu(s) = N^{-1}\sum_i \xi_i^{(\mu)} s_i$.
2. The replica-symmetric free energy and fixed-point equations for $(m,q,r)$ at finite $\beta$, their zero-temperature reduction and the unique fold of the resulting retrieval branch. The fold at $\alpha_c^{\mathrm{RS}} \approx 0.1379$ is a mean-field prediction, not a proved storage threshold.
3. Talagrand's (1998) exponential concentration bound for the Gibbs measure at small $\alpha > 0$ and large $\beta$, with the overlap neighborhoods and quantifiers over patterns and signs specified. Separately, the matching converses for exact stability of one fixed pattern and of all patterns simultaneously.

## Sources

- D. J. Amit, H. Gutfreund, and H. Sompolinsky, "Storing infinite numbers of patterns in a spin-glass model of neural networks," *Physical Review Letters* 55(14) (1985), 1530–1533. <https://doi.org/10.1103/PhysRevLett.55.1530>
- D. J. Amit, H. Gutfreund, and H. Sompolinsky, "Statistical mechanics of neural networks near saturation," *Annals of Physics* 173(1) (1987), 30–67. <https://doi.org/10.1016/0003-4916(87)90092-3>
- M. Talagrand, "Rigorous results for the Hopfield model with many patterns," *Probability Theory and Related Fields* 110(2) (1998), 177–276. <https://doi.org/10.1007/s004400050148>
