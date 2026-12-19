# Over-approximative reachability certification for shielded neural-network control systems

Although exact reachability for neural-network control systems is undecidable, combining a sound one-step reachable-set over-approximation with a verified backup-invariant set certifies infinite-horizon closed-loop safety.

Let $x_{k+1} = f(x_k, u_k, w_k)$ ($w_k \in W$) be a discrete-time plant with safe set $S \subseteq \mathbb{R}^n$, let $N : \mathbb{R}^n \to \mathbb{R}^m$ be a neural-network controller, and let $R \subseteq S$ be a verified backup-invariant set under a backup controller $u_{\mathrm{fb}} : R \to U$ (meaning $f(x, u_{\mathrm{fb}}(x), w) \in R$ for all $x \in R$ and $w \in W$). Suppose $\widehat{\mathrm{Post}} : \mathcal{P}(\mathbb{R}^n) \to \mathcal{P}(\mathbb{R}^n)$ is a sound one-step reachable-set over-approximation for the neural closed loop: for every $X \subseteq \mathbb{R}^n$,

$$
\bigl\{f(x, N(x), w) : x \in X,\; w \in W\bigr\} \subseteq \widehat{\mathrm{Post}}(X)
$$

(obtained, for instance, via interval bound propagation, linear-relaxation / polynomial rule inference, or zonotope propagation).

1. **Finite-horizon verification.** If $\widehat{\mathrm{Post}}^k(X_0) \subseteq S$ for every $k \in \{0, \dots, H\}$, then every true closed-loop trajectory from $X_0$ stays in $S$ for all $k \le H$.

2. **Infinite-horizon reachability-certified shield (combining sound over-approximation with the simplex safety shield).** Define the runtime shield at state $x \in R$ that applies $u = N(x)$ if $\widehat{\mathrm{Post}}(\{x\}) \subseteq R$ (equivalently if the over-approximated next state under $N(x)$ and all $w \in W$ lies inside $R$) and switches to $u_{\mathrm{fb}}(x)$ otherwise. Then every closed-loop trajectory starting in $R$ stays in $R \subseteq S$ for all $k \in \mathbb{N}$, providing a sound runtime safety envelope via one-step over-approximations despite the undecidability of exact NNCS reachability.

## Depends on

- [Neural-network control systems](../neural-network-control-systems.md)
- [The safe backward image of a backup-invariant set is invariant under the backup law](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/runtime-assurance/the-safe-backward-image-of-a-backup-invariant-set-is-invariant-under-the-backup-law.md)

## Proof depends on

- [Runtime safety shield (simplex) over discrete dynamics](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/runtime-safety-shield-over-discrete-dynamics.md)
- [The safe backward image of a backup-invariant set is invariant under the backup law](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/runtime-assurance/the-safe-backward-image-of-a-backup-invariant-set-is-invariant-under-the-backup-law.md)

## Background

- [Undecidability questions for projection-plant reachability](../projection-plant-reachability-undecidable.md): exact reachability and the restrictions on the controller
- [Safety of a sampled simplex architecture with latency](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/runtime-assurance/safety-of-a-sampled-simplex-architecture-with-latency.md): latency-aware simplex architecture

## Sources

- S. Dutta, X. Chen, and S. Sankaranarayanan, *Reachability analysis for neural feedback systems using regressive polynomial rule inference*, Proceedings of the 22nd ACM International Conference on Hybrid Systems: Computation and Control (HSCC 2019), 157–168, Section 3. <https://doi.org/10.1145/3302504.3311807>
- R. Ivanov, T. J. Carpenter, J. Weimer, R. Alur, G. J. Pappas, and I. Lee, *Verifying the safety of autonomous systems with neural network controllers*, ACM Transactions on Embedded Computing Systems 20(1) (2020), Article 7, Section 3. <https://doi.org/10.1145/3419742>
- K. P. Wabersich et al., *Data-driven safety filters*, IEEE Control Systems Magazine 43(5) (2023), 137–177, Section II–IV (reachability-based backup-set runtime assurance). <https://doi.org/10.1109/MCS.2023.3291885>
