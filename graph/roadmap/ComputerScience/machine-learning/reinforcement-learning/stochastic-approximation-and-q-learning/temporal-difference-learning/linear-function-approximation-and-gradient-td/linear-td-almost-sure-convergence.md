# Almost sure convergence of linear TD(λ)

Let $(i_t)_{t\ge0}$ be a Markov chain on a finite nonempty state space $S$, with
irreducible aperiodic transition matrix $P$, stationary probability vector $\pi$
and arbitrary initial law. The reward on a transition $i\to j$ is a bounded real
number $g(i,j)$. Fix a discount $0\le\gamma<1$ and a trace parameter $0\le\lambda\le1$.
Let the real feature matrix $\Phi$ have rows $\phi(i)^\top$ and $d\ge0$ linearly
independent columns. Write $D=\operatorname{diag}(\pi)$ and let $\Pi$ be the orthogonal
projection onto the column space of $\Phi$ for $\|v\|_D=\sqrt{v^\top Dv}$.

Take any $r_0\in\mathbb R^d$ and deterministic positive steps $\alpha_t$ satisfying
$\sum_{t\ge0}\alpha_t=\infty$ and $\sum_{t\ge0}\alpha_t^2<\infty$. At each time use
the next transition of this same chain, with the trace initially empty:

$$
\begin{aligned}
z_t&=\sum_{k=0}^t(\gamma\lambda)^{t-k}\phi(i_k),\\
\delta_t&=g(i_t,i_{t+1})+\gamma\phi(i_{t+1})^\top r_t-\phi(i_t)^\top r_t,\\
r_{t+1}&=r_t+\alpha_t z_t\delta_t.
\end{aligned}
$$

The current feature always has weight one. Then $r_t$ converges almost surely to
the unique $r^*$ solving

$$
\Phi r^*=\Pi T^{(\lambda)}(\Phi r^*),
$$

where $T^{(\lambda)}$ is the [λ-return operator](lambda-return-resolvent.md) for
$P,g,\gamma$. The [approximation error of this solution](projected-td-error-bound.md)
is a separate deterministic result.

## Expansion

The link between the recursion and the projected solution requires identifying
the trace observation's matrix and reward column, checking strict negativity in
parameter space, and identifying the zero of the limiting mean.

## Depends on

- [Finite-state Markov chain](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [The λ-return operator](lambda-return-resolvent.md)
- [Projection onto the feature space](projected-lambda-return-contraction.md)
- [Eligibility trace and TD error](linear-td-mean-update.md)
- [The projected fixed point and its approximation error](projected-td-error-bound.md)

## Proof depends on

- [Full support of the stationary distribution](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/stationary-pos.md)
- [Mean update and negative definiteness](linear-td-mean-update.md)
- [Linear stochastic approximation with Markov eligibility traces](linear-stochastic-approximation-with-traces.md)
- [The projected fixed point and its approximation error](projected-td-error-bound.md)

## Sources

- Derived here with the [on-policy prediction conventions](README.md#on-policy-prediction).
- Bibliographic locator retained from the ATLAS roadmap: J. N. Tsitsiklis and B. Van Roy,
  *An analysis of temporal-difference learning with function approximation*, IEEE Transactions
  on Automatic Control 42(5), 674–690, 1997, Theorem 1 (not read; unverified). <https://doi.org/10.1109/9.580874>
