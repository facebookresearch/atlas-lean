# IQC robustness and noise-sensitivity LMI for inexact gradient oracles

Adding an exogenous disturbance channel $w_k$ (modeling additive stochastic or adversarial gradient perturbations $u_k = \nabla f(y_k) + w_k$) to the Lur'e feedback loop turns the IQC dissipation LMI into an input-to-state stability and $\ell_2$-gain certificate quantifying the exact trade-off between convergence rate $\rho$ and noise amplification $\gamma$.

Let $0 < \mu < L < \infty$, let $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^d)$ with unique minimizer $x_\star$, and consider the perturbed Lur'e iteration

$$
\xi_{k+1} = (A \otimes I_d)\,\xi_k + (B \otimes I_d)\,\bigl(\nabla f(y_k) + w_k\bigr), \qquad y_k = (C \otimes I_d)\,\xi_k, \qquad z^{\text{perf}}_k = (C_z \otimes I_d)(\xi_k - \xi_\star),
$$

where $(w_k)_{k \ge 0}$ is an additive gradient error sequence. Suppose the augmented system with a $\rho$-hard IQC $(\Psi, M)$ ($\rho \in (0, 1)$) admits $P \succ 0$, $\lambda \ge 0$, and gain $\gamma > 0$ satisfying the **perturbed dissipation LMI**

$$
\begin{pmatrix} \hat{A}^\top P \hat{A} - \rho^2 P + C_z^\top C_z & \hat{A}^\top P \hat{B} & \hat{A}^\top P \hat{B}_w \\ \hat{B}^\top P \hat{A} & \hat{B}^\top P \hat{B} & \hat{B}^\top P \hat{B}_w \\ \hat{B}_w^\top P \hat{A} & \hat{B}_w^\top P \hat{B} & \hat{B}_w^\top P \hat{B}_w - \gamma^2 I \end{pmatrix} + \lambda \begin{pmatrix} \hat{C}^\top \\ \hat{D}^\top \\ 0 \end{pmatrix} M \begin{pmatrix} \hat{C} & \hat{D} & 0 \end{pmatrix} \preceq 0.
$$

Then for every horizon $N \ge 0$ and every perturbation sequence $(w_k)$, the **exponentially weighted input-to-state bound** holds:

$$
\hat{\xi}_N^\top(P \otimes I_d)\hat{\xi}_N + \sum_{k=0}^{N-1} \rho^{2(N - 1 - k)}\|z^{\text{perf}}_k\|^2 \le \rho^{2N}\hat{\xi}_0^\top(P \otimes I_d)\hat{\xi}_0 + \gamma^2 \sum_{k=0}^{N-1} \rho^{2(N - 1 - k)}\|w_k\|^2.
$$

Consequently, for bounded perturbations $\|w_k\| \le \delta$ (or zero-mean i.i.d. noise with $\mathbb{E}[\|w_k\|^2] \le \sigma^2$), the steady-state error satisfies $\limsup_{N \to \infty} \|z^{\text{perf}}_N\|^2 \le \frac{\gamma^2 \delta^2}{1 - \rho^2}$ (respectively $\frac{\gamma^2 \sigma^2}{1 - \rho^2}$), and at $\rho = 1$ with $\xi_0 = \xi_\star$ the $\ell_2$ gain from $w$ to $z^{\text{perf}}$ is at most $\gamma$.

This LMI reveals the fundamental rate-robustness trade-off of momentum methods: unregularized accelerated methods exhibit higher $\gamma$ than gradient descent, while Cyrus–Hu–Van Scoy–Lessard's Robust Momentum Method parametrizes the Pareto frontier between $\rho$ and $\gamma$.

## Depends on

- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)
- [Discrete-time dissipation inequality and an ℓ² gain certificate](../../../../control-theory/optimal-robust-and-adaptive-control/robust-and-h-infinity-control/discrete-time-dissipation-inequality-and-an-l2-gain-certificate.md)

## Proof depends on

- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)
- [Discrete-time dissipation inequality and an ℓ² gain certificate](../../../../control-theory/optimal-robust-and-adaptive-control/robust-and-h-infinity-control/discrete-time-dissipation-inequality-and-an-l2-gain-certificate.md)

## Sources

- L. Lessard, B. Recht, and A. Packard, "Analysis and design of optimization algorithms via integral quadratic constraints," *SIAM Journal on Optimization* 26(1):57–95, 2016, Section 5, [doi:10.1137/15M1009597](https://doi.org/10.1137/15M1009597).
- S. Cyrus, B. Hu, B. Van Scoy, and L. Lessard, "A robust accelerated optimization algorithm for strongly convex functions," *Proceedings of the 2018 Annual American Control Conference (ACC)*, pp. 1376–1381, 2018, [doi:10.23919/acc.2018.8430824](https://doi.org/10.23919/acc.2018.8430824).
