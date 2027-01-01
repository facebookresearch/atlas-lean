# Safe-by-design models and runtime assurance

Safe-by-design learned policies and runtime assurance: discrete-time CBFs and learned-policy safety filters, robust and probabilistic barrier margins, non-exchangeable, adaptive, and risk-control conformal guarantees, STL quantitative monitoring, RL safety shields, and reachability-certified shielding.

- [Discrete-time control barrier function](discrete-time-control-barrier-function.md)
- [Forward invariance under discrete-time control barrier functions](discrete-time-cbf-forward-invariance.md)
- [Minimum-intervention CBF safety filter for learned policies](cbf-safety-filter-for-learned-policies.md)
- [Forward invariance and zero-intervention optimality of CBF safety filters](safety-filter-invariance-and-minimal-intervention-optimality.md)
- [Robust CBF safety filter under bounded learned-dynamics error](robust-cbf-safety-filter-under-learned-dynamics-error.md)
- [Affine CBF constraint with a Gaussian process error box](affine-cbf-gaussian-process-constraint.md)
- [One-step barrier bound under a Gaussian process error box](one-step-gaussian-process-barrier-bound.md)
- [Finite-horizon CBF safety from per-step error events](finite-horizon-cbf-error-events.md)
- [Non-exchangeable weighted conformal coverage bound via total variation](conformal-prediction-beyond-exchangeability-weighted-tv-bound.md)
- [Impossibility of finite-sample distribution-free conditional coverage](impossibility-of-distribution-free-conditional-coverage.md)
- [Long-run coverage guarantee of adaptive conformal inference under arbitrary shift](adaptive-conformal-inference-long-run-coverage.md)
- [Conformal risk control for monotone bounded loss functions](conformal-risk-control-for-monotone-bounded-losses.md)
- [Joint-horizon conformal trajectory regions for safe planning](conformal-trajectory-prediction-and-safe-planning.md)
- [Signal Temporal Logic and quantitative robustness semantics](signal-temporal-logic-and-quantitative-robustness.md)
- [Soundness and perturbation margin of STL quantitative robustness](stl-quantitative-robustness-soundness.md)
- [Preemptive and post-posed safety shields for reinforcement learning](preemptive-and-postposed-safety-shields-for-rl.md)
- [Soundness and minimal interference of safety shields on learned policies](shield-soundness-and-minimal-interference.md)
- [Over-approximative reachability certification for shielded neural-network control systems](reachability-certified-neural-policy-shielding.md)

## Reachability and safety games

- [Nonanticipative disturbance strategies in a differential game](nonanticipative-disturbance-strategies.md)
- [Backward reachable tube of a closed target](backward-reachable-tube-of-a-closed-target.md)
- [Terminal value of the differential game with a freezing input](terminal-value-with-a-freezing-input.md)
- [Hamilton–Jacobi–Isaacs equation for backward capture](hji-equation-for-backward-capture.md)
- [Minimum-payoff safety value](minimum-payoff-safety-value.md)
- [Viability kernel for the attained minimum-payoff safety game](viability-kernel-of-the-minimum-payoff-game.md)
- [Least-restrictive switching with an infinite-horizon safety function](least-restrictive-switching-with-a-safety-function.md)

The capture problem asks whether the disturbance can force a hit. The safety problem asks whether the control can keep the margin nonnegative. A third problem, reaching a target while meeting constraints up to the hitting time, has two obstacles and terminal data given by the maximum of the target and constraint functions. See J. F. Fisac, M. Chen, C. J. Tomlin and S. S. Sastry, *Reach-avoid problems with time-varying dynamics, targets and constraints*, [submitted version, arXiv:1410.6445v2](https://arxiv.org/pdf/1410.6445v2), §2.3, (4), and §3, Theorem 1, (17a)–(17b); [HSCC 2015 edition, Theorem 1](https://doi.org/10.1145/2728606.2728612) (not read; unverified).

## Related topics

- [Carathéodory solution of a control-affine system](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/is-solution.md): an integral formulation for a more specific class of dynamics
- [Zero-sum vaccination game on a hesitancy-structured SIR system](../../../../Biology/epidemiology/epidemic-games/vaccination-strategies-and-epidemic-games/vaccination-hesitancy-differential-game/zero-sum-vaccination-game-on-a-hesitancy-structured-sir-system.md): a differential game with a distributed state
- [Discrete-time systems and safety](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/README.md): simplex safety shields, sampled latency assurance, and maximal controlled invariant sets
- [Nonlinear controllability and stabilisation](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/README.md): continuous-time control barrier functions and forward invariance
- [Split conformal prediction](../../../../Probability/hypothesis-testing/split-conformal-prediction/README.md): exchangeable finite-sample marginal coverage lower and upper bounds
- [Conformal prediction under covariate shift](../../../../Probability/hypothesis-testing/conformal-prediction-under-covariate-shift/README.md): likelihood-ratio weighted conformal prediction
