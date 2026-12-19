# Temporal-difference learning with linear function approximation

## On-policy prediction

A fixed policy gives a transition matrix $P$ on a finite nonempty state space, which
we may number $0,\ldots,m$. The reward for moving from $i$ to $j$ is $g(i,j)$ and
the discount is $0\le\gamma<1$. A feature vector $\phi(i)$ represents state $i$;
the prediction for a parameter vector $r$ is $\phi(i)^\top r$. The trace parameter
$0\le\lambda\le1$ weights earlier features by powers of $\gamma\lambda$.

The first four results identify the projected fixed point and bound its error
in the stationary norm. The next four explain why the sampled updates converge
to that point along a single trajectory, even when the chain starts out of
stationarity.

- [A transition matrix is nonexpansive in the stationary norm](stationary-norm-nonexpansiveness.md)
- [The λ-return operator and its resolvent](lambda-return-resolvent.md)
- [Contraction of the projected λ-return](projected-lambda-return-contraction.md)
- [Approximation error at the projected TD(λ) fixed point](projected-td-error-bound.md)
- [Mean and fluctuation bound for a Markov eligibility trace](markov-trace-moments.md)
- [Linear stochastic approximation with Markov eligibility traces](linear-stochastic-approximation-with-traces.md)
- [Mean update and negative definiteness for linear TD(λ)](linear-td-mean-update.md)
- [Almost sure convergence of linear TD(λ)](linear-td-almost-sure-convergence.md)

## Other sampling and finite-time bounds

Changing the initial distribution is not the same as repeatedly sampling current
states from a different distribution. The latter can cause divergence even with
the same conditional law for the next state.

- [Baird's counterexample: divergence of off-policy TD with linear features](baird-counterexample-off-policy-divergence.md)
- [Convergence of gradient temporal-difference methods (GTD2 and TDC)](convergence-of-gradient-temporal-difference-methods.md)
- [Bellman residual identity for the mean linear TD update](linear-td-mean-update-bellman-residual.md)
- [Feature norm equivalence for linear TD](linear-td-feature-norm-equivalence.md)
- [The mean direction of linear TD(0) is a pseudo-gradient](td-mean-direction-is-a-pseudo-gradient.md)
- [Finite-time bounds for linear TD(0) with independent observations](finite-time-bounds-for-linear-td-with-independent-observations.md)
- [Bias of projected linear TD(0) along a Markov trajectory](bias-of-projected-td-along-a-markov-trajectory.md)
- [Finite-time bounds for projected linear TD(0) on a Markov trajectory](finite-time-bounds-for-projected-td-on-a-markov-trajectory.md)
