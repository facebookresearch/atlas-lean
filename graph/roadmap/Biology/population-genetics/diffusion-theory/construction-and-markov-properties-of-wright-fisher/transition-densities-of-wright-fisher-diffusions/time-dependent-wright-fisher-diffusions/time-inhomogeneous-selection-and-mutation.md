# Wright–Fisher diffusions with time-dependent selection and mutation

When selection, mutation or population size change in time, the frequency follows a diffusion with time-dependent coefficients, written by Zhao, Lascoux, Overall and Waxman (2013, Appendix A, equation (A1)) as the forward equation $-\partial_tK = -\frac12\partial_x^2(VK) + \partial_x(MK)$ with infinitesimal variance $V(x, t)$ and drift $M(x, t)$, together with the probability $P_{fix}(T \mid x, t)$ that an allele at frequency $x$ at time $t$ is fixed by time $T$; the corresponding transition laws form a two-parameter evolution family rather than a semigroup. Evans, Shvets and Slatkin (2007, Section 5) treat a Wright–Fisher diffusion with constant selection and time-varying relative size $\rho(t)$, with drift $Sx(1 - x)$ and variance $x(1 - x)/\rho(t)$, and derive ordinary differential equations for the moments of the frequency density.

The part stated here concerns selection and mutation. Take $V(x, t) = x(1 - x)/\nu(t)$ and drift $b_t(x) = \alpha(t)x(1 - x) + \frac12(\theta_1(t)(1 - x) - \theta_2(t)x)$ in time units of the reference size. For the fixation claim assume no mutation, $\theta_1 = \theta_2 = 0$, so that both endpoints are absorbing; then a path that has hit $1$ by time $T$ is still at $1$ at time $T$, so $\{\tau_1 \le T\} = \{X_T = 1\}$ for the first hitting time $\tau_1$ of $1$. Under this assumption the fixation probability by time $T$, $P(T \mid x, t) = P_{x,t}(\tau_1 \le T)$, solves the backward equation

$$\partial_tP + \frac{x(1 - x)}{2\nu(t)}\partial_x^2P + b_t(x)\,\partial_xP = 0, \qquad P(T \mid 0, t) = 0, \quad P(T \mid 1, t) = 1,$$

with terminal value the indicator of $\{1\}$ at $t = T$. With mutation this identification fails: at a regular reflecting endpoint a path may hit $1$ and leave again before time $T$, so the terminal indicator of the unstopped process computes $P_{x,t}(X_T = 1)$, not $P_{x,t}(\tau_1 \le T)$. The first-passage probability in that case is a separate target, for the process stopped at $\tau_1$, with boundary value $1$ at $x = 1$ and the original boundary behavior at $0$.

Running the process on the genetic clock $A(t) = \int_0^t\nu(s)^{-1}ds$, which makes the variance $x(1 - x)$, multiplies the drift by $\nu$: in genetic time the scaled selection coefficient and mutation rates at time $t$ are $\nu(t)\alpha(t)$ and $\nu(t)\theta_i(t)$, which is the chain rule $\frac{d}{du} = \nu(t)\frac{d}{dt}$ for $u = A(t)$. The definition of the [time-inhomogeneous martingale problem](../../../fixation-and-absorption-in-the-wright-fisher-dif/time-inhomogeneous-martingale-problem.md) and the [deterministic clock change](../../../fixation-and-absorption-in-the-wright-fisher-dif/deterministic-clock-change-for-martingale-proble.md) itself are separate statements.

## Depends on

- [Time-inhomogeneous martingale problem](../../../fixation-and-absorption-in-the-wright-fisher-dif/time-inhomogeneous-martingale-problem.md)
- [Wright–Fisher generator with selection and two-way mutation](../../../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator.md) for the normalization $\nu\equiv 1$
- [Hitting time from a specified starting time](hitting-time-from-a-starting-time.md) for the target $\{1\}$, starting at $t$
- [Filtrations, stopping times and the stopped process](../../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Time-changed neutral diffusion under deterministic population-size change: construction and fixation](../../../fixation-and-absorption-in-the-wright-fisher-dif/time-changed-neutral-diffusion-under-determinist.md)
- [Fixation probability in a population of changing size](../../../fixation-and-absorption-in-the-wright-fisher-dif/fixation-probability-in-a-population-of-changing-size.md)

## Proof depends on

- [A visit bounds the hitting time from above](hitting-time-bound-from-membership.md): the direction from $X_T=1$ to $\tau_1\le T$.
- [Closed preimages under continuous maps](../../../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md) and [attainment of the infimum of a nonempty closed set bounded below](least-time-in-a-closed-set.md), for the first visit.
- [Hitting times of closed sets by continuous adapted processes](../../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md), for the stopping-time property with time measured from the start.
- [Reduction to the selection generator at zero mutation](../../../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator-zero-zero.md)
- [Absorption at zero](absorption-at-zero-under-constant-selection.md) and [absorption at one](absorption-at-one-under-constant-selection.md) in the case $\nu\equiv 1$, constant $\alpha$ and no mutation.
- [Derivative of an integral with variable upper limit](../../../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md) and the [chain rule](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md) for the clock calculation.
- [Deterministic clock change for the neutral generator](../../../fixation-and-absorption-in-the-wright-fisher-dif/deterministic-clock-change-for-martingale-proble.md)
- [Moment equations for the Wright–Fisher frequency spectrum under changing population size](../../../poisson-random-field-model/frequency-spectra-and-demographic-inference/moment-equations-for-the-frequency-spectrum.md) for the constant-selection case of Evans, Shvets and Slatkin.

## Expansion

Specify the hypotheses on the time-dependent coefficients for the evolution family and the change of clock with drift. Without mutation, establish absorption for varying coefficients and the backward equation with its boundary and terminal data. With mutation, give the boundary problem for first passage to $1$, keeping the behavior at $0$ distinct from stopping at $1$.

## Sources

- S. Zhao, M. Lascoux, A. D. J. Overall and D. Waxman, The characteristic trajectory of a fixing allele: a consequence of fictitious selection that arises from conditioning, Genetics 195 (2013), 993–1006, Appendix A, equations (A1)–(A4). <https://doi.org/10.1534/genetics.113.156059>
- S. N. Evans, Y. Shvets and M. Slatkin, Non-equilibrium theory of the allele frequency spectrum, Theor. Popul. Biol. 71 (2007), 109–119, Section 5. <https://doi.org/10.1016/j.tpb.2006.06.005>
