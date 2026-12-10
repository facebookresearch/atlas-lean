# High-probability finite-horizon CBF safety under probabilistic model envelopes

When a learned dynamics model error bound $\varepsilon_k$ holds with per-step confidence at least $1 - \delta$ (via Gaussian-process RKHS bounds or conformal calibration), enforcing the robustified CBF constraint certifies trajectory safety over horizon $H$ with probability at least $1 - H\delta$.

Let $H \ge 1$ be a finite horizon, let $\delta \in (0, 1/H)$, and consider a stochastic or unknown discrete-time system $x_{k+1} = f(x_k, u_k, w_k)$ with learned nominal predictor $\hat{f}$ and $L_h$-Lipschitz barrier $h : X \to \mathbb{R}$ defining $\mathcal{C} = \{x : h(x) \ge 0\}$.

Fix $\gamma \in (0, 1]$ and suppose that along a trajectory from $x_0 \in \mathcal{C}$ driven by the robustified CBF safety filter $u_k \in \widehat{K}_{\mathrm{rob}, k}(x_k) = \{u \in U : h(\hat{f}(x_k, u)) - L_h \varepsilon_k \ge (1 - \gamma) h(x_k)\}$ (assumed nonempty at each step $k < H$), the one-step prediction-error envelope satisfies

$$
\Pr\bigl(\|x_{k+1} - \hat{f}(x_k, u_k)\|_2 \le \varepsilon_k\bigr) \ge 1 - \delta \qquad \text{for every } k \in \{0, \dots, H - 1\}.
$$

Then by a union bound over the $H$ steps together with the deterministic robust-CBF induction, the closed-loop trajectory remains safe over the entire horizon with probability at least $1 - H\delta$:

$$
\Pr\bigl(x_k \in \mathcal{C} \text{ for all } k \in \{0, \dots, H\}\bigr) \ge 1 - H\delta.
$$

## Expansion

A complete expansion decomposes this interface theorem into concrete probabilistic-control leaves:

1. **Good-event union bound for stochastic dynamics.** Formalize the $H$-step intersection event $E = \bigcap_{k=0}^{H-1} \{\|x_{k+1} - \hat{f}(x_k, u_k)\|_2 \le \varepsilon_k\}$ with $\Pr(E) \ge 1 - H\delta$ and show deterministic safety on $E$.
2. **GP-RKHS uniform error envelope.** Connect to Gaussian-process posterior credible intervals for deterministic unknown dynamics in an RKHS.
3. **Conformal multi-step calibration.** Instantiate the error envelope via trajectory-level exchangeable rollouts under the fixed filtered policy (or account for closed-loop covariate shift induced by the filter via weighted/non-exchangeable conformal bounds).

## Depends on

- [Robust CBF safety filter under bounded learned-dynamics error](robust-cbf-safety-filter-under-learned-dynamics-error.md)
- [Split conformal coverage](../../../../Probability/hypothesis-testing/split-conformal-prediction/of-real-one-sub-le-measure-coe-le-split.md)

## Proof depends on

- [Robust CBF safety filter under bounded learned-dynamics error](robust-cbf-safety-filter-under-learned-dynamics-error.md)
- [Split conformal coverage](../../../../Probability/hypothesis-testing/split-conformal-prediction/of-real-one-sub-le-measure-coe-le-split.md)

## Sources

- R. Cheng, G. Orosz, R. M. Murray, and J. W. Burdick, *End-to-end safe reinforcement learning through barrier functions for safety-critical continuous control tasks*, AAAI 33(1) (2019), 3387–3395, Theorem 3. <https://doi.org/10.1609/aaai.v33i01.33013387>
- L. Lindemann, M. Cleaveland, G. Shim, and G. J. Pappas, *Safe planning in dynamic environments using conformal prediction*, IEEE Robotics and Automation Letters 8(8) (2023), 5116–5123, Theorem 1. <https://doi.org/10.1109/LRA.2023.3292071>
