# Unbiased forecasts bound downstream swap regret

A forecaster predicts an adversarial state in a convex compact set $C \subseteq \mathbb{R}^d$, and downstream decision makers best respond to each forecast as if it were correct. How much swap regret do they incur on a transcript whose forecasts are unbiased conditional on the events that each of them plays each action?

Consider sequential prediction, over rounds $t = 1, \dots, T$, of an adversarially chosen state $s_t$ in a convex compact set $C \subseteq \mathbb{R}^d$ by forecasts $\hat s_t \in C$, made after seeing a context $x_t$. A transcript is the sequence of contexts, forecasts and states $(x_t, \hat s_t, s_t)_{t \le T}$, and $\hat s_{t,i}$ and $s_{t,i}$ denote $i$-th coordinates. A conditioning event $E$ is a function of the context, the history and the forecast with values in $[0,1]$, written $E(x_t, \hat s_t)$.

Call a transcript $\alpha$-unbiased with respect to a family $\mathcal{E}$ of events, for a function $\alpha$, if $\big|\sum_{t \le T} E(x_t, \hat s_t)(\hat s_{t,i} - s_{t,i})\big| \le \alpha(n_T(E))$ for every $E \in \mathcal{E}$ and coordinate $i$, where $n_T(E) = \sum_{t \le T} E(x_t, \hat s_t)$.

A downstream decision maker has a set $A$ of $K$ actions and a utility $u : A \times C \to [0,1]$ that is linear and $L$-Lipschitz in the $\ell_\infty$ norm in the state. Lipschitz here means $|u(a, y) - u(a, y')| \le L\|y - y'\|_\infty$ for all $a \in A$ and $y, y' \in C$.

The decision maker best responds to the forecasts as if they were correct, playing $a_t = \delta_u(\hat s_t)$, where $\delta_u(\hat s) \in \arg\max_a u(a, \hat s)$ with ties broken lexicographically. Its binary best-response events are $E_{u,a}(\hat s) = \mathbf{1}[\delta_u(\hat s) = a]$ for $a \in A$, and the lexicographic tie-breaking makes them disjoint.

The decision maker's swap regret on the transcript is $\max_{\phi : A \to A} \frac{1}{T}\sum_{t \le T}\big(u(\phi(a_t), s_t) - u(a_t, s_t)\big)$. This is the largest average gain from replacing each played action $a$ by an action $\phi(a)$.

**Theorem.** Choosing $\mathcal{E}$ to consist of the binary best-response events $E_{u,a}$ of polynomially many downstream decision makers with $K$ actions and utilities $u : A \times C \to [0,1]$ that are linear and $L$-Lipschitz in the $\ell_\infty$ norm in the state, on every transcript that is $\alpha$-unbiased with respect to these events, each decision maker who best responds to the forecasts as if they were correct has swap regret at most $2L\sum_{a}\alpha(n_T(E_{u,a}))/T$, and at most $2LK\,\alpha(T/K)/T$ when $\alpha$ is concave, simultaneously. In particular, when $C$ is normalized so that $2\max_{y \in C}\|y\|_\infty \le 1$, a transcript on which the bias bound of [Unbiased high-dimensional forecasting algorithm](unbiased-high-dimensional-forecasting-algorithm.md) holds pathwise, with $\alpha(n) = O\big(\ln(2d|\mathcal{E}|T) + \sqrt{\ln(2d|\mathcal{E}|T)\,n}\big)$, gives swap regret $O\big(L\sqrt{K\ln(2d|\mathcal{E}|T)/T} + LK\ln(2d|\mathcal{E}|T)/T\big)$, the optimal $\tilde O(\sqrt{K/T})$ rate.

The expectation bound of [Unbiased high-dimensional forecasting algorithm](unbiased-high-dimensional-forecasting-algorithm.md) alone does not imply this pathwise premise without a separate concentration argument. The construction extends to large combinatorial action spaces, to extensive-form games, and to online multiclass prediction sets with multigroup coverage.

## Proof sketch

Consider unbiasedness conditioned on the event "the decision maker with utility $u$ best-responds with action $a$". It says that, on the rounds where that decision maker plays $a$, the average realized state equals the average forecast. Any swap $a \mapsto a'$ therefore gains at most the conditional bias times the utility's Lipschitz constant.

## Depends on

- [Swap regret](../../../GameTheory/noncooperative-games/no-regret-dynamics/external-and-swap-regret/swap-regret.md)
- [Unbiased high-dimensional forecasting algorithm](unbiased-high-dimensional-forecasting-algorithm.md)

## Proof depends on

None.

## Sources

- G. Noarov, R. Ramalingam, A. Roth, S. Xie, "High-Dimensional Prediction for Sequential Decision Making", ICML (2025), arXiv:2310.17651, Theorem 4.1.
