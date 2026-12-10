# Invariant extended Kalman filter and exact log-linear error dynamics

For any group-affine system $\dot\chi_t = f_{u_t}(\chi_t)$ on a matrix Lie group $G$, the right- and left-invariant estimation errors evolve autonomously independently of the state trajectory, and every solution $\xi_t$ of the linear Lie-algebra ODE $\dot\xi_t = A_t \xi_t$ satisfies $\eta_t = \exp_G(\xi_t^\wedge)$ exactly during propagation, yielding trajectory-independent local observer stability.

Let $\frac{d}{dt}\chi_t = f_{u_t}(\chi_t)$ be a smooth dynamical system on a matrix Lie group $G \subseteq \mathrm{GL}_N(\mathbb{R})$ with Lie algebra $\mathfrak{g} \cong \mathbb{R}^d$, and let $\hat\chi_t \in G$ follow the same propagation law $\frac{d}{dt}\hat\chi_t = f_{u_t}(\hat\chi_t)$ with invariant errors $\eta_t^R = \hat\chi_t \chi_t^{-1}$ and $\eta_t^L = \chi_t^{-1}\hat\chi_t$. Define $g_u^R(\eta) = f_u(\eta) - \eta f_u(I)$ and $g_u^L(\eta) = f_u(\eta) - f_u(I)\eta$.

**Theorem (Barrau–Bonnabel, 2017).**

1. **Autonomous error equivalence.** The following three conditions are equivalent:

    - the system $\dot\chi_t = f_{u_t}(\chi_t)$ is group-affine;
    - for all pairs of trajectories $(\chi_t, \hat\chi_t)$, the right-invariant error obeys the state-independent ODE $\dot\eta_t^R = g_{u_t}^R(\eta_t^R)$;
    - for all pairs of trajectories $(\chi_t, \hat\chi_t)$, the left-invariant error obeys the state-independent ODE $\dot\eta_t^L = g_{u_t}^L(\eta_t^L)$.

2. **Exact log-linear propagation.** For a group-affine system, define the linear map $A_t^R \in \mathbb{R}^{d \times d}$ by $(A_t^R \xi)^\wedge = D g_{u_t}^R(I)[\xi^\wedge]$. Then for every trajectory of $\dot\xi_t = A_t^R \xi_t$, the matrix exponential $\eta_t^R = \exp_G(\xi_t^\wedge)$ solves the **exact nonlinear** error ODE $\frac{d}{dt}\eta_t^R = g_{u_t}^R(\eta_t^R)$ identically (with zero linearization error in propagation, regardless of the magnitude of $\xi_t$).

3. **Invariant EKF local stability.** For discrete-time right-invariant observations $Y_k = \chi_{t_k}^{-1} b + V_k$, the right-IEKF update $\hat\chi_k^+ = \exp_G((K_k(\hat\chi_k^- Y_k - b))^\wedge)\hat\chi_k^-$ (and symmetrically for left-invariant observations $Y_k = \chi_{t_k} b + V_k$, the left-IEKF update

    $$
    \hat\chi_k^+ = \hat\chi_k^- \exp_G\Big(\big(K_k\big((\hat\chi_k^-)^{-1} Y_k - b\big)\big)^\wedge\Big),
    $$

    respectively) yields deterministic error linearization matrices $(A_t, H_k)$ independent of $\hat\chi$; under uniform observability of $(A_t, H_k)$ and positive-definite covariance tuning, the noise-free IEKF is a locally exponentially stable observer with uniform domain of attraction along trajectories.

**Proof.** Differentiating $\eta^R = \hat\chi \chi^{-1}$ gives

$$
\dot\eta^R = f_u(\hat\chi)\chi^{-1} - \hat\chi \chi^{-1} f_u(\chi)\chi^{-1} = f_u(\eta^R \chi)\chi^{-1} - \eta^R f_u(\chi)\chi^{-1}.
$$

Substituting the group-affine identity for $f_u(\eta^R \chi)$ cancels $\eta^R f_u(\chi)\chi^{-1}$ identically, leaving $\dot\eta^R = f_u(\eta^R) - \eta^R f_u(I) = g_u^R(\eta^R)$ independent of $\chi$ (and conversely setting $\chi = \chi_2$, $\eta^R = \chi_1$ recovers the group-affine identity). For part 2, since $g_u^R(\eta_1 \eta_2) = g_u^R(\eta_1)\eta_2 + \eta_1 g_u^R(\eta_2)$ is a derivation of group multiplication at every $t$, the flow of $g_u^R$ is a group automorphism of $G$, which by Lie theory conjugates one-parameter subgroups via the linear Lie-algebra differential $A_t^R$: $\phi_t(\exp_G(\xi_0^\wedge)) = \exp_G(\xi_t^\wedge)$ where $\dot\xi_t = A_t^R \xi_t$. For part 3, the right-invariant innovation evaluates to

$$
\tilde Y_k = \hat\chi_k^- Y_k - b = \eta_k^R b - b + \hat\chi_k^- V_k,
$$

whose noise-free first-order expansion in $\xi_k^R$ is $(\xi_k^R)^\wedge b = H_k \xi_k^R$ independent of $\hat\chi$; combining exact log-linear propagation with uniform observability of $(A_t, H_k)$ yields deterministic local exponential observer convergence by standard uniform-observability Riccati Lyapunov analysis (Barrau and Bonnabel 2017).

## Depends on

- [Group-affine dynamical systems on matrix Lie groups](group-affine-systems-on-matrix-lie-groups.md)

## Proof depends on

- [Group-affine dynamical systems on matrix Lie groups](group-affine-systems-on-matrix-lie-groups.md)

## Background

- [Local exponential stability of the discrete-time extended Kalman filter](local-exponential-stability-of-the-extended-kalman-filter.md): classical Euclidean EKF local stability for comparison.

## Sources

- A. Barrau and S. Bonnabel, *The Invariant Extended Kalman Filter as a Stable Observer*, IEEE Transactions on Automatic Control 62(4) (2017), 1797–1812, [doi:10.1109/TAC.2016.2594085](https://doi.org/10.1109/TAC.2016.2594085), autonomous invariant error, exact log-linear propagation, and IEKF local stability.
