# Forward invariance and zero-intervention optimality of CBF safety filters

Whenever $K_{\mathrm{cbf}}(x)$ is nonempty, closed, and convex (on $\mathcal{C}$ in discrete time, or on an open neighborhood $D \supseteq \mathcal{C}$ in continuous time), the CBF safety filter renders $\mathcal{C}$ forward invariant while leaving already-safe actions unaltered.

Let $\pi_\theta : X \to \mathbb{R}^m$ be an arbitrary learned policy wrapped by the minimum-intervention CBF safety filter $\pi_{\mathrm{safe}}(x) = \arg\min_{u \in K_{\mathrm{cbf}}(x)} \frac{1}{2}\|u - \pi_\theta(x)\|_2^2$, where $K_{\mathrm{cbf}}(x) \subseteq U$ is nonempty, closed, and convex for every $x \in \mathcal{C} = \{x : h(x) \ge 0\}$.

Then:

1. **Unique minimal intervention.** For every $x \in \mathcal{C}$, $\pi_{\mathrm{safe}}(x)$ is the unique Euclidean projection of $\pi_\theta(x)$ onto $K_{\mathrm{cbf}}(x)$, satisfying $\|\pi_{\mathrm{safe}}(x) - \pi_\theta(x)\|_2 \le \|u - \pi_\theta(x)\|_2$ for all $u \in K_{\mathrm{cbf}}(x)$.

2. **Zero intervention on safe actions.** $\pi_{\mathrm{safe}}(x) = \pi_\theta(x)$ if and only if $\pi_\theta(x) \in K_{\mathrm{cbf}}(x)$.

3. **Policy-agnostic safety guarantee.** In discrete time, every trajectory from $x_0 \in \mathcal{C}$ under $\pi_{\mathrm{safe}}$ remains in $\mathcal{C}$ for all $k \in \mathbb{N}$ regardless of $\pi_\theta$; in continuous-time control-affine dynamics $\dot{x} = f(x) + g(x) u$ with locally Lipschitz $f, g$, $h \in C^1(D)$ on an open neighborhood $D \supseteq \mathcal{C}$, extended class-$\mathcal{K}$ function $\alpha$, and $\pi_{\mathrm{safe}}$ locally Lipschitz with $\pi_{\mathrm{safe}}(x) \in K_{\mathrm{cbf}}(x)$ for every $x \in D$, every solution from $x(0) \in \mathcal{C}$ remains in $\mathcal{C}$ on its maximal interval of existence.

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
