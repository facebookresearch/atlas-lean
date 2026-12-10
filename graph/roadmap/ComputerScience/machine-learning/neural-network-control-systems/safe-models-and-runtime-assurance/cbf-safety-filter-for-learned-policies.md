# Minimum-intervention CBF safety filter for learned policies

A CBF safety filter wraps an arbitrary learned policy $\pi_\theta$ by projecting its proposed action $\pi_\theta(x)$ in Euclidean norm onto the CBF-admissible safe control set $K_{\mathrm{cbf}}(x)$, modifying the policy only when safety requires it.

Let $\pi_\theta : X \to \mathbb{R}^m$ be an arbitrary nominal or learned feedback policy (such as a neural-network policy) for a controlled system equipped with a safe set $\mathcal{C} = \{x : h(x) \ge 0\}$ and a nonempty closed convex CBF-admissible control set $K_{\mathrm{cbf}}(x) \subseteq U$ at each $x \in \mathcal{C}$:

1. in continuous-time control-affine dynamics $\dot{x} = f(x) + g(x) u$ with extended class-$\mathcal{K}$ function $\alpha$, $K_{\mathrm{cbf}}(x) = \{u \in U : L_f h(x) + L_g h(x) u + \alpha(h(x)) \ge 0\}$ (a closed half-space intersected with a convex input set $U$);
2. in discrete-time dynamics $x_{k+1} = f(x_k, u_k)$ with $\gamma \in (0, 1]$ and $u \mapsto h(f(x, u))$ concave on convex $U$, $K_{\mathrm{cbf}}(x) = \{u \in U : h(f(x, u)) \ge (1 - \gamma) h(x)\}$.

The **minimum-intervention CBF safety filter** applied to $\pi_\theta$ is the filtered policy

$$
\pi_{\mathrm{safe}}(x) = \arg\min_{u \in K_{\mathrm{cbf}}(x)} \frac{1}{2}\|u - \pi_\theta(x)\|_2^2,
$$

which is uniquely well-defined whenever $K_{\mathrm{cbf}}(x)$ is nonempty, closed, and convex in $\mathbb{R}^m$.

## Depends on

- [Discrete-time control barrier function](discrete-time-control-barrier-function.md)
- [Neural-network control systems](../neural-network-control-systems.md)
- [Control barrier functions keep the safe set forward invariant](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Proof depends on

- [Discrete-time control barrier function](discrete-time-control-barrier-function.md)
- [Control barrier functions keep the safe set forward invariant](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Sources

- R. Cheng, G. Orosz, R. M. Murray, and J. W. Burdick, *End-to-end safe reinforcement learning through barrier functions for safety-critical continuous control tasks*, Proceedings of the AAAI Conference on Artificial Intelligence 33(1) (2019), 3387–3395, Section 3. <https://doi.org/10.1609/aaai.v33i01.33013387>
- K. P. Wabersich, A. J. Taylor, J. J. Choi, K. Sreenath, C. J. Tomlin, A. D. Ames, and M. N. Zeilinger, *Data-driven safety filters: Hamilton–Jacobi reachability, control barrier functions, and predictive methods for uncertain systems*, IEEE Control Systems Magazine 43(5) (2023), 137–177, Section III. <https://doi.org/10.1109/MCS.2023.3291885>
