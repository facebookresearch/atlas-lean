# Robust CBF safety filter under bounded learned-dynamics error

When true dynamics deviate from a learned nominal model $\hat{f}$ by at most $\varepsilon(x)$ and the barrier $h$ is $L_h$-Lipschitz, tightening the discrete-time CBF constraint by $L_h \varepsilon(x)$ preserves exact forward invariance for the true plant.

Let $x_{k+1} = f(x_k, u_k)$ be the true discrete-time dynamics on $X \subseteq \mathbb{R}^n$, and let $\hat{f} : X \times U \to X$ be a learned nominal dynamics model satisfying the pointwise model-error bound

$$
\|f(x, u) - \hat{f}(x, u)\|_2 \le \varepsilon(x) \qquad \text{for all } x \in \mathcal{C},\; u \in U,
$$

where $\varepsilon : \mathcal{C} \to [0, \infty)$ is a known error envelope. Suppose $h : X \to \mathbb{R}$ is globally $L_h$-Lipschitz with respect to $\|\cdot\|_2$ ($L_h \ge 0$) and defines $\mathcal{C} = \{x \in X : h(x) \ge 0\}$, and fix $\gamma \in (0, 1]$.

Define the **robustified CBF admissible set** using only the nominal model $\hat{f}$:

$$
\widehat{K}_{\mathrm{rob}}(x) = \bigl\{u \in U : h\bigl(\hat{f}(x, u)\bigr) - L_h \varepsilon(x) \ge (1 - \gamma)\, h(x)\bigr\}.
$$

If $\widehat{K}_{\mathrm{rob}}(x)$ is nonempty for all $x \in \mathcal{C}$ and a filtered policy satisfies $\pi(x) \in \widehat{K}_{\mathrm{rob}}(x)$ on $\mathcal{C}$, then every trajectory of the **true** system $x_{k+1} = f(x_k, \pi(x_k))$ starting in $\mathcal{C}$ satisfies $h(x_k) \ge (1 - \gamma)^k h(x_0) \ge 0$ for all $k \in \mathbb{N}$.

**Proof.** For any $x \in \mathcal{C}$ and $u \in \widehat{K}_{\mathrm{rob}}(x)$, $L_h$-Lipschitzness of $h$ gives $h(f(x, u)) \ge h(\hat{f}(x, u)) - L_h \|f(x, u) - \hat{f}(x, u)\|_2 \ge h(\hat{f}(x, u)) - L_h \varepsilon(x) \ge (1 - \gamma) h(x)$, so $\widehat{K}_{\mathrm{rob}}(x) \subseteq K_{\mathrm{cbf}}^{\mathrm{true}}(x)$ and forward invariance follows from the DT-CBF theorem.

## Depends on

- [Forward invariance under discrete-time control barrier functions](discrete-time-cbf-forward-invariance.md)
- [Minimum-intervention CBF safety filter for learned policies](cbf-safety-filter-for-learned-policies.md)

## Proof depends on

- [Forward invariance under discrete-time control barrier functions](discrete-time-cbf-forward-invariance.md)

## Background

- [Zeroing CBF robustness and input-to-state safety](../../../../Physics/classical-mechanics/robot-dynamics-and-control/zeroing-cbf-robustness-and-input-to-state-safety.md): continuous-time input-to-state safety under bounded disturbances

## Sources

- A. J. Taylor, A. Singletary, Y. Yue, and A. D. Ames, *A control barrier perspective on episodic learning via projection-to-state safety*, IEEE Control Systems Letters 5(3) (2021), 1019–1024, Section III. <https://doi.org/10.1109/LCSYS.2020.3009082>
- K. P. Wabersich, A. J. Taylor, J. J. Choi, K. Sreenath, C. J. Tomlin, A. D. Ames, and M. N. Zeilinger, *Data-driven safety filters: Hamilton–Jacobi reachability, control barrier functions, and predictive methods for uncertain systems*, IEEE Control Systems Magazine 43(5) (2023), 137–177, Section III (robust safety filters; the discrete-time Lipschitz tightening proof above is self-contained). <https://doi.org/10.1109/MCS.2023.3291885>
