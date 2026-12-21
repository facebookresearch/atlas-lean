# Minimax value of online prediction

Fix an integer $T\ge 1$. Write $\Delta(S)$ for the probability measures on a measurable space $S$: the learner's set $A$ below carries a fixed σ-algebra, and $Y\subseteq\mathbb R$ its Borel σ-algebra. The minimax value is the cumulative expected regret evaluated by nesting the round operations below, with round $1$ outermost and round $T$ innermost. Each round can use all earlier moves, including the learner's past draws. The adversary sees the current distribution but not its draw when choosing the outcome. The definition assumes that every expectation in the nesting exists, so that the value is an element of $[-\infty,+\infty]$.

**General game.** Let $A$ and $Z$ be nonempty move spaces, $\varnothing\ne\mathcal F\subseteq A$ the comparator set and $\ell:A\times Z\to\mathbb R$ the loss. To obtain $V_T(\mathcal F,Z)$, apply the round operations

$$
\inf_{q_t\in\Delta(A)}\sup_{z_t\in Z}\mathbb E_{a_t\sim q_t}
$$

to the terminal regret

$$
\sum_{t=1}^T\ell(a_t,z_t)-\inf_{f\in\mathcal F}\sum_{t=1}^T\ell(f,z_t).
$$

The game is proper when $A=\mathcal F$; improper play allows a larger decision set.

**Supervised game.** Let $X$ be nonempty, $\varnothing\ne Y\subseteq\mathbb R$, $\varnothing\ne\mathcal F\subseteq Y^X$ and $\ell:Y\times Y\to\mathbb R$. The adversary reveals the input before the learner chooses a distribution on predictions. The value $V_T^S(\mathcal F)$ uses the operations

$$
\sup_{x_t\in X}\inf_{q_t\in\Delta(Y)}\sup_{y_t\in Y}\mathbb E_{\hat y_t\sim q_t}
$$

and terminal regret

$$
\sum_{t=1}^T\ell(\hat y_t,y_t)-\inf_{f\in\mathcal F}\sum_{t=1}^T\ell(f(x_t),y_t).
$$

Only the comparator must come from $\mathcal F$. In either game, online learnability means $\limsup_{T\to\infty} V_T/T\le 0$, using the corresponding value and a separate game for each horizon.

## Depends on

- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Sources

- A. Rakhlin, K. Sridharan and A. Tewari, [*Online Learning via Sequential Complexities*](https://jmlr.org/papers/volume16/rakhlin15a/rakhlin15a.pdf), Journal of Machine Learning Research 16 (2015), §§1–2, pp. 156–158, equation (1), Definition 2 and improper play; §5.1, equation (10), pp. 162–163.
