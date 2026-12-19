# One-step barrier bound under a Gaussian process error box

Fix a state $s$ of the discrete-time system $s^+ = f(s) + g(s)a + d(s)$ and an affine
barrier $h(s) = p^\top s + q$. Let $\mu_d(s)$ and $\sigma_d(s)$ be the Gaussian process
posterior mean and standard deviation vectors. Use the multiplier $k_\delta \ge 0$ and
lower barrier estimate $B$ of the affine CBF constraint, with $0 \le \delta,\eta \le 1$.

On a common probability space, let the action $a$ and slack $\epsilon$ satisfy the
actuator limits and $B(s,a) \ge (1-\eta)h(s) - \epsilon$ at every outcome. Assume that
admissible transitions remain in the state space, so $s^+ \in S$ at every outcome. If
$\mu_d$ and $\sigma_d$ are posterior quantities given observed data, both probabilities below are conditional on the same
observed data. Assume the events below are measurable and that the box covers all
coordinates at this fixed query $s$:

$$
\Pr\bigl(|d(s)-\mu_d(s)| \le k_\delta \sigma_d(s)\bigr) \ge 1-\delta.
$$

Then the true next state satisfies

$$
\Pr\bigl(h(s^+) \ge B(s,a) \ge (1-\eta)h(s)-\epsilon\bigr) \ge 1-\delta.
$$

For $\epsilon=0$ and $s \in C$, this gives $\Pr(s^+ \in C) \ge 1-\delta$, since
$s^+ \in S$ and $h(s^+) \ge (1-\eta)h(s) \ge 0$ on the box event. The bound concerns one
fixed query; coverage at a fixed query does not by itself give coverage at queries chosen
adaptively, such as the states along a closed-loop trajectory.

## Depends on

- [Affine CBF constraint with a Gaussian process error box](affine-cbf-gaussian-process-constraint.md)
- [Discrete-time dynamical system (input-driven state-update map)](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/discrete-time-dynamical-system.md)
- [Discrete-time control barrier function](discrete-time-control-barrier-function.md)
- [The Gaussian-process posterior](../../supervised-learning/gaussian-process-regression/cond-distrib-test-given-targets.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Termwise comparison of finite sums](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)
- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)

## Sources

- R. Cheng, G. Orosz, R. M. Murray and J. W. Burdick, [*End-to-End Safe Reinforcement Learning through Barrier Functions for Safety-Critical Continuous Control Tasks*](https://ojs.aaai.org/index.php/AAAI/article/download/4213/4091), AAAI 33(1) (2019), pp. 3389-3390, (5), (9) and the proof of Lemma 1, (10)-(11) (one step).
