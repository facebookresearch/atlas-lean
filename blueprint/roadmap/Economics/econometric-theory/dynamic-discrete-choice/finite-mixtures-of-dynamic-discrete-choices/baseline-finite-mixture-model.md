# Baseline finite mixture model of dynamic discrete choices

Agents belong to one of $M$ unobserved types $m = 1, \dots, M$ with probabilities $\pi_m > 0$. Each is observed for $T$ periods, choosing $a_t \in A = \{0, 1\}$ in an observed state $x_t$ in a finite set $X$. Under the *baseline assumptions* the choice probabilities $P^m(a_t \mid x_t)$ do not depend on $t$ or on lagged $(x_{t-1}, a_{t-1})$ given $x_t$, and the state transition $f(x_t \mid x_{t-1}, a_{t-1}) > 0$ is common to all types and stationary. The distribution of a history is then

$$
P(\{a_t, x_t\}_{t=1}^T) = \sum_{m=1}^M \pi_m\, p^{*m}(x_1, a_1) \prod_{t=2}^T f(x_t \mid x_{t-1}, a_{t-1})\, P^m(a_t \mid x_t),
$$

with type-specific initial distributions $p^{*m}$. Because $f$ is the same for every type, summing this distribution over $a_t$ and over all periods other than $t - 1$ and $t$ gives $P(x_t \mid x_{t-1}, a_{t-1}) = f(x_t \mid x_{t-1}, a_{t-1})$ whenever $P(x_{t-1}, a_{t-1}) > 0$, so $f$ is the observed conditional law of $x_t$ given $(x_{t-1}, a_{t-1})$ at every transition of a history of positive probability. As $f > 0$, dividing by it gives the observable function

$$
\tilde P(\{a_t, x_t\}_{t=1}^T) = \sum_{m=1}^M \pi_m\, p^{*m}(x_1, a_1) \prod_{t=2}^T P^m(a_t \mid x_t),
$$

which is $0$ on histories of probability $0$.

Write $\lambda^{*m}_\xi = p^{*m}((a_1, x_1) = (1, \xi))$ and $\lambda^m_\xi = P^m(a = 1 \mid x = \xi)$ for $\xi \in X$, $V = \operatorname{diag}(\pi_1, \dots, \pi_M)$ and $D_k = \operatorname{diag}(\lambda^{*1}_k, \dots, \lambda^{*M}_k)$. For $\xi_1, \dots, \xi_{M-1} \in X$, $L$ is the $M \times M$ matrix whose $m$-th row is $(1, \lambda^m_{\xi_1}, \dots, \lambda^m_{\xi_{M-1}})$. From $T = 3$ observed periods with every $a_t = 1$, the observable functions

$$
F^*_{x_1, x_2, x_3} = \sum_m \pi_m \lambda^{*m}_{x_1}\lambda^m_{x_2}\lambda^m_{x_3}, \quad F_{x_2, x_3} = \sum_m \pi_m \lambda^m_{x_2}\lambda^m_{x_3},
$$

and their marginals $F^*_{x_1, x_2}$, $F^*_{x_1}$, $F_{x}$ are arranged, for $k \in X$, into the $M \times M$ matrices $\mathbf{P}$, with entries $1$, $F_{\xi_j}$ and $F_{\xi_i, \xi_j}$, and $\mathbf{P}_k$, with entries $F^*_k$, $F^*_{k, \xi_j}$ and $F^*_{k, \xi_i, \xi_j}$, in the same pattern. The parameters $\{\pi_m, p^{*m}, P^m\}$ are *nonparametrically identified* if they are uniquely determined, up to a permutation of the types, by the distribution of the observed histories.

## Depends on

None: the definition uses only standard probability and linear-algebra notation (random variables, conditional distributions and expectations, Euclidean vectors).

## Proof depends on

None: this page defines objects and states no result that needs a proof.

## Sources

- H. Kasahara and K. Shimotsu, "Nonparametric identification of finite mixture models of dynamic discrete choices", *Econometrica* 77(1):135–175, 2009, <https://doi.org/10.3982/ECTA6763>: Section 2, the definition of nonparametric identification, Assumption 1, equations (8)–(17).
