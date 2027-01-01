# A dependency model with several components: growth from the independent state

There are $m \ge 1$ components, for example copies of a gene or introns. Each is in one of the states $0$ (self-sufficient, no interaction), $1$ (self-sufficient, with a gratuitous interaction) and $2$ (dependent on the interaction), as in the [three-state model](a-three-state-model-of-constructive-neutral-evol.md). Consider the continuous-time Markov chain $X_t$ on $\{0, 1, 2\}^m$ in which one component changes at a time: the component $i$ moves from $x_i < 2$ to $x_i + 1$ with the rate $u_i(x) \ge 0$, and from $x_i > 0$ to $x_i - 1$ with the rate $v_i(x) \ge 0$. The rates can depend on the states of all components.

Suppose that interactions and dependence in some components do not make it harder for the others to acquire them, or easier to lose them: for $x \le y$ (in every component) and each $i$ with $x_i = y_i$

$$
u_i(x) \le u_i(y) \quad \text{and} \quad v_i(x) \ge v_i(y) .
$$

This holds in particular if the components are independent. Let $D_t$ be the number of components in state $2$ at time $t$.

1. If all components start in state $0$, then the law of $X_t$ increases with $t$ in the sense of [stochastic domination](../../Probability/correlation-inequalities/first-order-stochastic-domination/first-order-stochastic-domination.md) for the order on $\{0, 1, 2\}^m$. In particular $\mathbb E D_t$ and $\mathbb P(D_t \ge k)$ do not decrease, for any $k$. If all components start in state $2$, the law of $X_t$ decreases with $t$.
2. Suppose that $v_i(x) = 0$ if $x_i = 2$, and that there are $a, c > 0$ and $b \ge 0$ with $u_i(x) \ge a$ if $x_i = 0$, and $u_i(x) \ge c$ and $v_i(x) \le b$ if $x_i = 1$. Then the state in which all components are dependent is absorbing, and it is reached almost surely, from the start in state $0$ in a mean time of at most $m (a + b + c) / (a c)$.
3. Suppose that the components are independent and that the component $i$ has the rates $a_i, b_i, c_i, d_i > 0$ of the three-state model. Then $\mathbb E D_t$ increases from $0$ to

    $$
    \sum_{i=1}^m \frac{a_i c_i}{b_i d_i + a_i d_i + a_i c_i} .
    $$

In item 1 there is no condition on the size of the rates of loss. The number of dependent components grows because of the state at the start, and it does not show that gains are more frequent than losses. The model does not cover rates that violate the condition of monotonicity.

## Depends on

- [A three-state dependency model of constructive neutral evolution](a-three-state-model-of-constructive-neutral-evol.md)
- [First-order stochastic domination](../../Probability/correlation-inequalities/first-order-stochastic-domination/first-order-stochastic-domination.md)
- [Rate matrix](../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Transition semigroup of a continuous-time Markov chain](../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Hitting time of a continuous-time Markov chain](../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)

## Proof depends on

- [Monotone transition semigroups on a finite ordered set](../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/monotone-transition-semigroups-on-a-finite-ordered-set.md) and [monotone nearest-neighbour rates on a product of chains](../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/monotone-nearest-neighbour-rates-on-a-product-of-chains.md), for item 1
- [Characterizations and closure properties of stochastic domination](../../Probability/correlation-inequalities/first-order-stochastic-domination/stochastic-domination-characterizations.md), for the mean in item 1
- [Transition probabilities of the constructed chain](../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-eq.md), for the law of $X_t$
- [Minimality of the mean hitting time](../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/lintegral-ctmc-hitting-time-le.md) and [jump matrix of a rate matrix](../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-matrix.md), for the mean time in item 2
- [A three-state dependency model of constructive neutral evolution](a-three-state-model-of-constructive-neutral-evol.md), for the stationary law of one component
- [Kolmogorov backward equation](../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/has-deriv-at-ctmc-transition-backward.md), for the law of one independent component
- [Total-variation convergence to equilibrium for countable continuous-time chains](../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/total-variation-convergence-for-countable-ctmcs.md), for the limit in item 3

## Expansion

The monotonicity in item 1 has pages of its own, and the mean time in item 2 follows from the linked bound for hitting times. It remains to find the places in the cited article for the mechanism, and to compare the model with it.

## Sources

- A. Stoltzfus, "Constructive neutral evolution: exploring evolutionary theory's curious disconnect", Biology Direct 7 (2012), 35, <https://doi.org/10.1186/1745-6150-7-35> (not read; unverified), for the mechanism that the model describes.

The model with several components, the statements and their proofs are derived here.
