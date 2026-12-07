# Hamilton–Jacobi–Isaacs reachability value function and least-restrictive safety filter

In a bounded-disturbance differential game, the maximal safe backward reachable tube is characterized as the zero superlevel set of the viscosity solution to a Hamilton–Jacobi–Isaacs variational inequality, yielding the least-restrictive runtime safety filter.

Consider a continuous-time controlled plant $\dot{x} = f(x, u, d)$ on $\mathbb{R}^n$ with compact control set $U \subseteq \mathbb{R}^m$, compact disturbance set $D \subseteq \mathbb{R}^p$, bounded and Lipschitz dynamics $f$, and a bounded Lipschitz safety margin function $\ell : \mathbb{R}^n \to \mathbb{R}$ whose zero superlevel set $\mathcal{L} = \{x \in \mathbb{R}^n : \ell(x) \ge 0\}$ is the safe set.

For horizon $T > 0$, define the safety value function over nonanticipative disturbance strategies $\gamma_d$:

$$
V(x, t) = \inf_{\gamma_d} \sup_{u(\cdot)} \min_{s \in [t, T]} \ell\bigl(x(s)\bigr), \qquad t \in [0, T].
$$

Under the Isaacs and Lipschitz hypotheses of Mitchell, Bayen, and Tomlin (2005) and Fisac et al. (2015, 2019):

1. **HJI variational inequality (Fisac et al., HSCC 2015, Theorem 1; Mitchell–Bayen–Tomlin, 2005, Theorem 2).** $V$ is the unique bounded continuous viscosity solution of the terminal-value Hamilton–Jacobi–Isaacs variational inequality

$$
\min\Bigl\{\ell(x) - V(x, t),\; \frac{\partial V}{\partial t}(x, t) + \max_{u \in U} \min_{d \in D} \nabla_x V(x, t)^\top f(x, u, d)\Bigr\} = 0, \qquad V(x, T) = \ell(x)
$$

(equivalent to the $\min\{0, H\}$ form for time-invariant target sets).


2. **Maximal safe set and least-restrictive filter (Fisac et al., IEEE TAC 2019, Section III).** A state $x$ can be kept inside $\mathcal{L}$ over $[t, T]$ against every disturbance if and only if $V(x, t) \ge 0$. Assuming the infinite-horizon limit $V_\infty(x) = \lim_{T \to \infty} V(x, 0)$ exists and is differentiable near the switching layer $\{x : 0 \le V_\infty(x) \le \epsilon\}$ ($\epsilon > 0$), wrapping any learned policy $\pi_\theta$ with a filter that switches to the HJI safety controller $u^*(x) \in \arg\max_{u \in U} \min_{d \in D} \nabla V_\infty(x)^\top f(x, u, d)$ whenever $V_\infty(x) \le \epsilon$ renders $\{V_\infty \ge 0\}$ forward invariant.

## Expansion

A complete expansion decomposes Hamilton–Jacobi reachability into modular formal leaves:

1. **Dynamic programming principle for min-over-time differential games.** Prove the Bellman / Isaacs dynamic programming principle for $V(x, t) = \inf_{\gamma_d} \sup_u \min_{s \in [t, T]} \ell(x(s))$.
2. **Viscosity solution characterization (Mitchell–Bayen–Tomlin 2005, Theorem 2; Fisac et al. 2015, Theorem 1).** Prove that $V$ solves the HJI variational inequality in the Crandall–Lions viscosity sense and establish uniqueness via comparison.
3. **Least-restrictive switching safety filter (Fisac et al., 2019).** Under existence and differentiability of $V_\infty$ on the switching layer $\{0 \le V_\infty \le \epsilon\}$, show that switching to $u^*$ whenever $V_\infty(x) \le \epsilon$ maintains invariance of $\{V_\infty \ge 0\}$ while leaving $\pi_\theta$ unconstrained in $\{V_\infty > \epsilon\}$.

## Depends on

- [Over-approximative reachability certification for shielded neural-network control systems](reachability-certified-neural-policy-shielding.md)
- [Control barrier functions keep the safe set forward invariant](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Proof depends on

- [Over-approximative reachability certification for shielded neural-network control systems](reachability-certified-neural-policy-shielding.md)
- [Control barrier functions keep the safe set forward invariant](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Sources

- I. M. Mitchell, A. M. Bayen, and C. J. Tomlin, *A time-dependent Hamilton–Jacobi formulation of reachable sets for continuous dynamic games*, IEEE Transactions on Automatic Control 50(7) (2005), 947–957, Theorem 2. <https://doi.org/10.1109/TAC.2005.851439>
- J. F. Fisac, M. Chen, C. J. Tomlin, and S. S. Sastry, *Reach-avoid problems with time-varying dynamics, targets and constraints*, Proceedings of the 18th International Conference on Hybrid Systems: Computation and Control (HSCC 2015), 11–20, Theorem 1. <https://doi.org/10.1145/2728606.2728612>
- J. F. Fisac, A. K. Akametalu, M. N. Zeilinger, S. Kaynama, J. Gillula, and C. J. Tomlin, *A general safety framework for learning-based control in uncertain robotic systems*, IEEE Transactions on Automatic Control 64(7) (2019), 2737–2752, Section III. <https://doi.org/10.1109/TAC.2018.2876389>
