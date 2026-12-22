# Equivalence of automated Lyapunov SDP verification and one-step PEP

For a stationary first-order method on $\mathcal{F}_{\mu, L}(H)$ ($0 < \mu < L < \infty$) and a fixed contraction factor $\rho \in (0, 1]$, existence of a quadratic-plus-objective Lyapunov function $V_k$ satisfying $V_{k+1} \le \rho^2 V_k$ over all $f \in \mathcal{F}_{\mu, L}(H)$ is equivalent to feasibility of a single-step dual PEP / IQC linear matrix inequality.

Let $0 < \mu < L < \infty$, let $\rho \in (0, 1]$, and consider a stationary $p$-state Lur'e first-order method $G = (A, B, C, D)$ acting on $f \in \mathcal{F}_{\mu, L}(H)$ (with $\dim H \ge p + 2$). Consider the Taylor–Van Scoy–Lessard family of quadratic-plus-objective candidate Lyapunov functions

$$
V(\xi_k, f) := c\bigl(f(x_k) - f(x_\star)\bigr) + \left\langle \begin{pmatrix} \xi_k - \xi_\star \\ \nabla f(x_k) \end{pmatrix},\; (P \otimes I_H)\begin{pmatrix} \xi_k - \xi_\star \\ \nabla f(x_k) \end{pmatrix} \right\rangle,
$$

with $P \in \mathbb{S}^{p+1}_+$ and $c \ge 0$ (not both zero, so $V(\xi_k, f) \ge 0$ for every $f \in \mathcal{F}_{\mu, L}(H)$ and $V(\xi_\star, f) = 0$). Then the following two statements are equivalent:

1. **Universal one-step contraction:** For every $f \in \mathcal{F}_{\mu, L}(H)$ with minimizer $x_\star$ and every state $\xi_k \in H^p$, the algorithm satisfies $V(\xi_{k+1}, f) \le \rho^2 V(\xi_k, f)$.
2. **Feasibility of the Lyapunov SDP:** The dual of the one-step potential PEP—equivalently an IQC-style LMI in the variables $(P, c, \lambda)$ with $\lambda_{ij} \ge 0$ on the $\mathcal{F}_{\mu, L}$ interpolation inequalities among the points evaluated in one step—is feasible.

In particular, holding $\rho$ fixed makes the joint search for *both* the Lyapunov parameters $(P, c)$ and the proof multipliers $\lambda$ a single convex SDP, enabling bisection over $\rho$ to find the sharpest possible quadratic-plus-objective Lyapunov rate automatically. Proof follows from exactness of the one-step PEP SDP (without dimension relaxation for $\dim H \ge p + 2$) together with strong SDP duality under Slater's condition.

## Depends on

- [Potential-function and Lyapunov PEP formulation](../performance-estimation-semidefinite-framework/lyapunov-and-potential-function-pep-formulation.md)
- [Strong SDP duality and completeness of sum-of-squares PEP certificates](../performance-estimation-semidefinite-framework/strong-sdp-duality-and-completeness-of-sos-certificates.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)

## Proof depends on

- [Strong SDP duality and completeness of sum-of-squares PEP certificates](../performance-estimation-semidefinite-framework/strong-sdp-duality-and-completeness-of-sos-certificates.md)
- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)

## Sources

- A. Taylor, B. Van Scoy, and L. Lessard, "Lyapunov functions for first-order methods: tight automated convergence guarantees," *Proceedings of the 35th International Conference on Machine Learning (ICML 2018)*, PMLR 80:4897–4906, 2018, Section 3, Lemma 2 (Section 4.1) and Theorem 5 (Section 4.2, proved in Section 5), the lemma and the theorem stated there for $0 < \mu \le L$; this page takes $\mu < L$, [PMLR v80](https://proceedings.mlr.press/v80/taylor18a.html).
