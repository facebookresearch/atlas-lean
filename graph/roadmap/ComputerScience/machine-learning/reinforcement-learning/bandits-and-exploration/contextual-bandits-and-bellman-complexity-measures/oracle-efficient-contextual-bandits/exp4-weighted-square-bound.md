# Weighted square bound for Exp4 expert estimates

Fix positive integers $K,N,T$. Take a fixed reward table $x\in[0,1]^{T\times K}$ and $N$ experts with fixed
sequences of probability vectors $\xi^i(t)$ on the $K$ arms. Suppose one expert assigns probability $1/K$ to
each arm in every round. Run Exp4 with $0<\gamma<1$.

In round $t$, let $q_i(t)$ be expert $i$'s weight divided by the total expert weight before the draw. Write $p_j(t)$
for the probability of drawing arm $j$ and $a_t$ for the arm drawn. The arm estimates $\hat x_j(t)$ vanish off
$a_t$ and $\hat x_{a_t}(t)=x_{a_t}(t)/p_{a_t}(t)$. Let $\hat y_i(t)=\sum_{j=1}^K\xi^i_j(t)\hat x_j(t)$.
For each $t\in\{1,\ldots,T\}$ and every sequence of draws through that round,

$$
\sum_{i=1}^N q_i(t)\hat y_i(t)^2
\le \frac{p_{a_t}(t)\hat x_{a_t}(t)^2}{1-\gamma}
\le \frac{\hat x_{a_t}(t)}{1-\gamma}.
$$

## Depends on

- [Oblivious adversarial bandits](../../multi-armed-bandits/oblivious-adversarial-bandits.md)
- [The Exp4 algorithm](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4.md)
- [Importance Estimate](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/importance-estimate.md)

## Proof depends on

None.

## Sources

- P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, [*The Nonstochastic Multiarmed Bandit Problem*](https://cesa-bianchi.di.unimi.it/Pubblicazioni/J18.pdf), SIAM Journal on Computing 32(1) (2002), 48–77, published text, Section 7, Theorem 7.1 and Figure 5, pp. 65–66 (setup and estimates), and the proof on p. 67 (bound on the weighted sum of squares, in the case $\gamma<1$).
