# Affine CBF constraint with a Gaussian process error box

Consider a discrete-time system with states $s \in S \subseteq \mathbb{R}^n$ and actions
$a \in A \subseteq \mathbb{R}^m$. Its next state is

$$
s^+ = f(s) + g(s)a + d(s),
$$

where $f,d : S \to S$ and $g : S \to \mathbb{R}^{n \times m}$. The maps $f,g$ are known
and $d$ is unknown. Let $h(s) = p^\top s + q$ for $p \in \mathbb{R}^n$ and $q \in \mathbb{R}$,
with safe set $C = \{s \in S : h(s) \ge 0\}$.

At $s$, write $\mu_d(s)$ and $\sigma_d(s)$ for the vectors of Gaussian process posterior
means and standard deviations of the components of $d$. For a multiplier $k_\delta \ge 0$
at error level $\delta \in [0,1]$, the error box is given by

$$
|d(s) - \mu_d(s)| \le k_\delta \sigma_d(s),
$$

with absolute values and inequalities taken componentwise. Define the lower barrier estimate

$$
B(s,a) = p^\top \bigl(f(s) + g(s)a + \mu_d(s)\bigr) + q - k_\delta |p|^\top \sigma_d(s).
$$

For $\eta \in [0,1]$, the discrete-time control barrier function (CBF) constraint with
slack $\epsilon \in \mathbb{R}$ in the control problem of Cheng et al. is

$$
B(s,a) \ge (1-\eta) h(s) - \epsilon.
$$

The actuator limits are $a_i^{\mathrm{low}} \le a_i \le a_i^{\mathrm{high}}$ for each
$i=1,\ldots,m$. The case $\eta=0$ is included here.

## Depends on

- [Discrete-time dynamical system (input-driven state-update map)](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/discrete-time-dynamical-system.md)
- [Discrete-time control barrier function](discrete-time-control-barrier-function.md)
- [The Gaussian-process posterior](../../supervised-learning/gaussian-process-regression/cond-distrib-test-given-targets.md)

## Proof depends on

None.

## Sources

- R. Cheng, G. Orosz, R. M. Murray and J. W. Burdick, [*End-to-End Safe Reinforcement Learning through Barrier Functions for Safety-Critical Continuous Control Tasks*](https://ojs.aaai.org/index.php/AAAI/article/download/4213/4091), AAAI 33(1) (2019), pp. 3388-3389, (1), (5)-(7), Definition 1 and the constraints in (9).
