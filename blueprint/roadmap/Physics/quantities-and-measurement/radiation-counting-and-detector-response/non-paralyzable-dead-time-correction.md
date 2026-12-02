# Non-paralyzable dead-time correction

In the non-paralyzable dead-time model the recorded rate $m = n / (1 + n\tau)$ is a strictly increasing bijection from true rates $n \ge 0$ onto $[0, 1/\tau)$, inverted by $n = m / (1 - m\tau)$.

Let $\tau > 0$ be the dead time that follows every recorded event. Events of a steady Poisson stream of true rate $n \ge 0$ that arrive during a dead interval are lost and do not extend it. The mean interval between recorded events is then $1/n + \tau$, so the recorded rate is

$$
m(n) = \frac{n}{1 + n\tau}.
$$

**Theorem.** For $\tau > 0$:

1. $m$ is strictly increasing on $[0, \infty)$, with $m(0) = 0$ and $m(n) < 1/\tau$ for every $n$, and $m(n) \to 1/\tau$ as $n \to \infty$;
2. $m$ maps $[0, \infty)$ bijectively onto $[0, 1/\tau)$, and the true rate is recovered from a recorded rate $0 \le m < 1/\tau$ as

    $$
    n = \frac{m}{1 - m\tau};
    $$

3. the fraction of events lost is $(n - m(n))/n = n\tau / (1 + n\tau)$ for $n > 0$, and equals the fraction $m\tau$ of time the counter is dead.

A recorded rate $m \ge 1/\tau$ is incompatible with the model: the correction formula would give a nonpositive or undefined true rate, so the inversion is stated only on $[0, 1/\tau)$. Rates and $1/\tau$ carry the same unit (counts per unit time), so $n\tau$ and $m\tau$ are dimensionless.

## Depends on

None.

## Proof depends on

None.

## Expansion

Strict monotonicity follows from $m'(n) = 1/(1 + n\tau)^2 > 0$, and $1/\tau - m(n) = 1/(\tau(1 + n\tau)) > 0$. Solving $m(1 + n\tau) = n$ for $n$ gives $n(1 - m\tau) = m$, which has the nonnegative solution $m/(1 - m\tau)$ exactly when $0 \le m < 1/\tau$. The loss fraction is $1 - 1/(1 + n\tau)$, and $m\tau = n\tau/(1 + n\tau)$. The rate formula itself is the renewal-reward argument the source gives: the mean cycle between recorded events is one dead interval plus one exponential waiting time of mean $1/n$.

## Sources

- Y. Chen and M. Mecklenburg, *An Improved Paralyzable Detector Model*, arXiv preprint (2026), [arXiv:2603.23540v2](https://arxiv.org/abs/2603.23540v2), Eq. (1) and the discussion of the non-paralyzable model.
- MIT Department of Physics, *Compton Scattering* (Junior Lab lab guide), MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, [course resource](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp1/): the dead time of the pulse-height analyser.
