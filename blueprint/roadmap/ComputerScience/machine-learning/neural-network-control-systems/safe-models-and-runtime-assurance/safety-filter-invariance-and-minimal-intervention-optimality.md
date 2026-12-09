# Forward invariance and zero-intervention optimality of CBF safety filters

Whenever $K_{\mathrm{cbf}}(x)$ is nonempty, closed, and convex, the CBF safety filter is the unique minimal intervention and leaves already-safe actions unaltered, and in discrete time it renders $\mathcal{C}$ forward invariant.

Let $\pi_\theta : X \to \mathbb{R}^m$ be an arbitrary learned policy wrapped by the minimum-intervention CBF safety filter $\pi_{\mathrm{safe}}(x) = \arg\min_{u \in K_{\mathrm{cbf}}(x)} \frac{1}{2}\|u - \pi_\theta(x)\|_2^2$, where $K_{\mathrm{cbf}}(x) \subseteq U$ is nonempty, closed, and convex for every $x \in \mathcal{C} = \{x : h(x) \ge 0\}$.

Then:

1. **Unique minimal intervention.** For every $x \in \mathcal{C}$, $\pi_{\mathrm{safe}}(x)$ is the unique Euclidean projection of $\pi_\theta(x)$ onto $K_{\mathrm{cbf}}(x)$, satisfying $\|\pi_{\mathrm{safe}}(x) - \pi_\theta(x)\|_2 \le \|u - \pi_\theta(x)\|_2$ for all $u \in K_{\mathrm{cbf}}(x)$.

2. **Zero intervention on safe actions.** $\pi_{\mathrm{safe}}(x) = \pi_\theta(x)$ if and only if $\pi_\theta(x) \in K_{\mathrm{cbf}}(x)$.

3. **Policy-agnostic safety guarantee.** In discrete time, every trajectory from $x_0 \in \mathcal{C}$ under $\pi_{\mathrm{safe}}$ remains in $\mathcal{C}$ for all $k \in \mathbb{N}$ regardless of $\pi_\theta$. The continuous-time counterpart is part 1 of [Control barrier functions keep the safe set forward invariant](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md).

## Depends on

- [Minimum-intervention CBF safety filter for learned policies](cbf-safety-filter-for-learned-policies.md)
- [Forward invariance under discrete-time control barrier functions](discrete-time-cbf-forward-invariance.md)

## Proof depends on

- [Minimum-intervention CBF safety filter for learned policies](cbf-safety-filter-for-learned-policies.md)
- [Forward invariance under discrete-time control barrier functions](discrete-time-cbf-forward-invariance.md)
- [Control barrier functions keep the safe set forward invariant](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Sources

- R. Cheng, G. Orosz, R. M. Murray, and J. W. Burdick, *End-to-end safe reinforcement learning through barrier functions for safety-critical continuous control tasks*, AAAI 33(1) (2019), 3387–3395, Theorem 1. <https://doi.org/10.1609/aaai.v33i01.33013387>
- K. P. Wabersich et al., *Data-driven safety filters*, IEEE Control Systems Magazine 43(5) (2023), 137–177, Section III. <https://doi.org/10.1109/MCS.2023.3291885>
