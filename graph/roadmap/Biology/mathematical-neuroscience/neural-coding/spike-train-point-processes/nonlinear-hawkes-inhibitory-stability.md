# Brémaud–Massoulié stability of nonlinear and inhibitory Hawkes networks

For nonlinear Hawkes spiking networks permitting negative inhibitory interaction kernels and Lipschitz firing-rate transfer functions, a stationary law exists, and is unique among stationary laws with finite mean rates, whenever the Lipschitz-weighted absolute-kernel matrix has spectral radius below one.

**Theorem.** Let $N = (N_1, \dots, N_d)$ be a $d$-variate nonlinear Hawkes point process, that is, a multivariate simple process with no simultaneous jumps across components, with conditional intensities

$$
\lambda_i(t \mid \mathcal{H}_t) = \psi_i\!\left(\mu_i + \sum_{j=1}^d \int_{(-\infty, t)} h_{ij}(t - s)\, dN_j(s)\right) \qquad (i = 1, \dots, d),
$$

where each transfer function $\psi_i : \mathbb{R} \to [0, \infty)$ is globally $\alpha_i$-Lipschitz ($\alpha_i > 0$), $\mu_i \in \mathbb{R}$, and each measurable signed interaction kernel $h_{ij} : (0, \infty) \to \mathbb{R}$ is integrable ($\int_0^\infty |h_{ij}(u)|\, du < \infty$). Define the nonnegative matrix $M_{ij} = \alpha_i \int_0^\infty |h_{ij}(u)|\, du$. If $\rho(M) < 1$, then a stationary version of $N$ with finite mean rates exists, and its law is unique among stationary laws with finite mean rates. For any non-stationary process started from an admissible initial history, the future after time $t$, shifted back to start at zero, converges in distribution to the stationary law on $[0,\infty)$ as $t\to\infty$; the retained initial history is not part of this convergence. Under the additional first-moment kernel condition $\int_0^\infty t\,|h_{ij}(t)|\, dt < \infty$ for all $i, j$ and the corresponding finite-moment initial-history condition (Brémaud–Massoulié Theorem 7(iii')), the convergence of the shifted future holds in total variation.

## Depends on

- [Linear multivariate Hawkes self- and mutually exciting spike process](linear-hawkes-spike-process.md)
- [Spectral-radius stationarity criterion and mean rates of linear Hawkes processes](hawkes-spectral-radius-stationarity-criterion.md)
- [Initial-history conditions for nonlinear Hawkes stability](nonlinear-hawkes-initial-history-conditions.md)

## Proof depends on

- [Linear multivariate Hawkes self- and mutually exciting spike process](linear-hawkes-spike-process.md)
- [Spectral-radius stationarity criterion and mean rates of linear Hawkes processes](hawkes-spectral-radius-stationarity-criterion.md)
- [Common-Poisson Picard iteration for nonlinear Hawkes processes](nonlinear-hawkes-poisson-picard-iteration.md)
- [Matrix bound for successive nonlinear Hawkes Picard intensities](nonlinear-hawkes-picard-discrepancy-bound.md)
- [Convergence of nonlinear Hawkes Picard intensities](nonlinear-hawkes-picard-intensity-convergence.md)

## Expansion

The common-Poisson Picard construction, its matrix discrepancy bound, and the almost-sure and $L^1$ convergence of the iterated intensities at each fixed time give the candidate stationary intensity. The initial-history conditions distinguish the distribution and total-variation cases. To complete the proof, identify the limiting thinning as a stationary solution, use the moving-window discrepancy bound to establish convergence in distribution and uniqueness among stationary laws with finite firing rates, and use the kernel first-moment condition to establish finite-time coupling for the total-variation conclusion.

## Sources

- P. Brémaud and L. Massoulié, "Stability of nonlinear Hawkes processes," *Annals of Probability* 24(3) (1996), 1563–1588, Theorem 7. <https://doi.org/10.1214/aop/1065725193>
- N. R. Hansen, P. Reynaud-Bouret, and V. Rivoirard, "Lasso and probabilistic inequalities for multivariate point processes," *Bernoulli* 21(1) (2015), 83–143. <https://doi.org/10.3150/13-BEJ562>
