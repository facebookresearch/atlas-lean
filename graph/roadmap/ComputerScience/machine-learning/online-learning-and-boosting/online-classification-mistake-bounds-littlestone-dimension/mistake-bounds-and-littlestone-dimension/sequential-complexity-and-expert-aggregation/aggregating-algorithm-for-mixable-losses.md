# Vovk's aggregating algorithm achieves ln N regret for mixable losses

For any mixable loss, Vovk's aggregating algorithm predicts with cumulative loss at most the best expert's loss plus $(\ln N)/\eta$, a regret independent of the number of rounds.

**Theorem (aggregating algorithm for mixable losses).** Let $\Omega$ be an outcome space, $\Gamma$ a prediction space and $\lambda : \Gamma \times \Omega \to [0, \infty)$ a loss; losses that can be infinite, such as the logarithmic loss at the boundary, are covered on every round sequence along which all expert losses $\lambda(\gamma_{i,t}, \omega_t)$ are finite, which keeps every weight positive. For $\eta > 0$, the loss is $\eta$-mixable if for every probability vector $(p_1, \dots, p_N)$ and predictions $\gamma_1, \dots, \gamma_N \in \Gamma$ there is $\gamma \in \Gamma$ with

$$
\lambda(\gamma, \omega) \le -\frac{1}{\eta} \ln \sum_{i=1}^{N} p_i \, e^{-\eta \lambda(\gamma_i, \omega)} \quad \text{for all } \omega \in \Omega .
$$

The aggregating algorithm keeps weights $w_{i,t} \propto e^{-\eta L_{i,t-1}}$, where $L_{i,t-1}$ is expert $i$'s cumulative loss, and predicts any such $\gamma$ for the current expert predictions and weights. If $\lambda$ is $\eta$-mixable, then for every sequence of outcomes and expert predictions and every $T \ge 1$, its cumulative loss satisfies

$$
L_T \le \min_{1 \le i \le N} L_{i,T} + \frac{\ln N}{\eta} .
$$

More generally, for any loss and any $c \ge 1$, $\eta > 0$ for which the mixability inequality holds with a factor $c$ in front of the right-hand side, $L_T \le c \, L_{i,T} + \frac{c}{\eta} \ln N$ for all $i$, and, under the source's regularity conditions on the game (a compact prediction space and a continuous loss), the set of pairs $(c, a)$ for which some algorithm guarantees $L_T \le c L_{i,T} + a \ln N$ for all $N$ is exactly the set attained by the aggregating algorithm. The square loss on $[0, 1]$ is $2$-mixable and the logarithmic loss is $1$-mixable.

## Expansion

Finite expert losses keep the weights $w_{i,t}$ positive and the potential finite; if every expert had infinite loss the weights would be undefined. The potential $W_t = \sum_i e^{-\eta L_{i,t}}$ satisfies $-\frac1\eta \ln(W_t / W_{t-1}) \ge \lambda(\gamma_t, \omega_t)$ by mixability, so summing gives $L_T \le -\frac1\eta \ln(W_T/W_0) \le L_{i,T} + \frac{\ln N}{\eta}$. Optimality uses a game-theoretic argument with adversarial experts. Pages needed: mixability and the mixability curve, the potential telescoping, the computation of mixability constants for square and log loss, and the lower-bound construction.

## Depends on

- [Multiplicative weights (polynomial weights) algorithm](../../../prediction-with-expert-advice/regret-in-the-experts-setting/polynomial-weights-algorithm.md)

## Proof depends on

- [Multiplicative weights (polynomial weights) algorithm](../../../prediction-with-expert-advice/regret-in-the-experts-setting/polynomial-weights-algorithm.md)

## Sources

- V. Vovk, *A game of prediction with expert advice*, Journal of Computer and System Sciences 56(2), 153-173, 1998, main loss bound of the aggregating algorithm and its optimality for mixable games. <https://doi.org/10.1006/jcss.1997.1556>
