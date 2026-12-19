# One-step barrier bound under a Gaussian process error box

Fix a state $s$ of the discrete-time system $s^+ = f(s) + g(s)a + d(s)$ and an affine
barrier $h(s) = p^\top s + q$. Let $\mu_d(s)$ and $\sigma_d(s)$ be the Gaussian process
posterior mean and standard deviation vectors. Use the multiplier $k_\delta \ge 0$ and
lower barrier estimate $B$ of the affine CBF constraint, with $0 \le \delta,\eta \le 1$.

On a common probability space, let the action $a$ and slack $\epsilon$ satisfy the
actuator limits and $B(s,a) \ge (1-\eta)h(s) - \epsilon$ at every outcome. Assume the
events below are measurable and that the box covers all coordinates at this query:

$$
\Pr\bigl(|d(s)-\mu_d(s)| \le k_\delta \sigma_d(s)\bigr) \ge 1-\delta.
$$

Then the true next state satisfies

$$
\Pr\bigl(h(s^+) \ge B(s,a) \ge (1-\eta)h(s)-\epsilon\bigr) \ge 1-\delta.
$$

For $\epsilon=0$ and $h(s) \ge 0$, this gives $\Pr(h(s^+) \ge 0) \ge 1-\delta$.

## Depends on

- [Affine CBF constraint with a Gaussian process error box](affine-cbf-gaussian-process-constraint.md)
- [Discrete-time dynamical system (input-driven state-update map)](../../../../Analysis/control-theory/discrete-time-systems-and-safety/discrete-time-dynamical-system.md)
- [Discrete-time control barrier function](discrete-time-control-barrier-function.md)
- [The Gaussian-process posterior](../../supervised-learning/gaussian-process-regression/cond-distrib-test-given-targets.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Termwise comparison of finite sums](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)
- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)

## Sources

- R. Cheng, G. Orosz, R. M. Murray and J. W. Burdick, [*End-to-End Safe Reinforcement Learning through Barrier Functions for Safety-Critical Continuous Control Tasks*](https://ojs.aaai.org/index.php/AAAI/article/download/4213/4091), AAAI 33(1) (2019), pp. 3389-3390, (5), (9) and the proof of Lemma 1, (10)-(11) (one step).
