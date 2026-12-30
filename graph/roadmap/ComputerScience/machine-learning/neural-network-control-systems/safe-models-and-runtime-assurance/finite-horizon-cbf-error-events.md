# Finite-horizon CBF safety from per-step error events

The target is a bound for a whole trajectory, not just one query. Let $H \ge 1$ be an
integer, $0 < \delta < 1/H$ and $0 < \gamma \le 1$. Consider states
$x_k \in X \subseteq \mathbb{R}^n$ with $x_{k+1}=f(x_k,u_k,w_k)$, where $u_k \in U$ is a control
and $w_k \in W$ a disturbance. Let $f : X \times U \times W \to X$ be the true update and
$\hat f : X \times U \to X$ the predictor. Let $h:X \to \mathbb R$
be $L_h$-Lipschitz in Euclidean norm, with $L_h \ge 0$, and put $C=\{x \in X : h(x) \ge 0\}$.

Start in $C$. At each $k < H$, let $\varepsilon_k \ge 0$ and take $u_k$ from the nonempty
set of controls satisfying

$$
h(\hat f(x_k,u_k))-L_h\varepsilon_k \ge (1-\gamma)h(x_k).
$$

Under the resulting trajectory law, suppose the events in question are measurable and

$$
\Pr\bigl(\|x_{k+1}-\hat f(x_k,u_k)\|_2 \le \varepsilon_k\bigr) \ge 1-\delta
\qquad (0 \le k < H).
$$

The bound to establish is

$$
\Pr\bigl(x_k \in C\text{ for all }0 \le k \le H\bigr) \ge 1-H\delta.
$$

## Expansion

1. Give a source or a checked proof for the finite-horizon implication. The intended argument works on the intersection of the per-step error events under the trajectory law: on that intersection, a local Lipschitz comparison $h(x_{k+1}) \ge h(\hat f(x_k,u_k)) - L_h\varepsilon_k$ and induction on $k$ keep every state in $C$, and Boole's inequality bounds the probability of the union of the $H$ failure events by $H\delta$. No independence of the events is needed. The deterministic robust CBF result does not apply directly, since it assumes a uniform error envelope over all safe states and actions. A page stating the local Lipschitz comparison for a real-valued Lipschitz function is still missing.
2. Specify a uniform Gaussian process error bound for deterministic dynamics in a reproducing kernel Hilbert space that covers the states selected by the controller.
3. Calibrate the errors on exchangeable trajectories under the fixed filtered policy, or use weighted conformal bounds to account for a change of policy.

## Depends on

- [Discrete-time dynamical system (input-driven state-update map)](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/discrete-time-dynamical-system.md)
- [Discrete-time control barrier function](discrete-time-control-barrier-function.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Prob properties](../../../../Probability/distributions/distribution-functions/characterization-of-distribution-functions/prob-properties.md)

## Background

- [Robust CBF safety filter under bounded learned-dynamics error](robust-cbf-safety-filter-under-learned-dynamics-error.md): the deterministic result under a uniform error envelope
- [One-step barrier bound under a Gaussian process error box](one-step-gaussian-process-barrier-bound.md)
- [The Gaussian-process posterior](../../supervised-learning/gaussian-process-regression/cond-distrib-test-given-targets.md)
- [Split conformal coverage](../../../../Probability/hypothesis-testing/split-conformal-prediction/of-real-one-sub-le-measure-coe-le-split.md)
- [Joint-horizon conformal trajectory regions for safe planning](conformal-trajectory-prediction-and-safe-planning.md)
- [Non-exchangeable weighted conformal coverage bound via total variation](conformal-prediction-beyond-exchangeability-weighted-tv-bound.md)

## Sources

- For the affine barrier and the Gaussian process box only: R. Cheng, G. Orosz, R. M. Murray and J. W. Burdick, [*End-to-End Safe Reinforcement Learning through Barrier Functions for Safety-Critical Continuous Control Tasks*](https://ojs.aaai.org/index.php/AAAI/article/download/4213/4091), AAAI 33(1) (2019), pp. 3389-3390, (5), (9) and Lemma 1, (10)-(11).
- For the conformal planning question: L. Lindemann, M. Cleaveland, G. Shim and G. J. Pappas, [*Safe Planning in Dynamic Environments Using Conformal Prediction*](https://doi.org/10.1109/LRA.2023.3292071), IEEE Robotics and Automation Letters 8(8) (2023), pp. 5116-5123, Theorem 1 (not read; unverified).
