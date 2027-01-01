# Log-weight bounds for Exp4

Let $K,N,T$ be positive integers. Before play fix rewards $x_j(t)\in[0,1]$ for the $K$ arms and advice vectors
$\xi^i(t)$ for the $N$ experts, each a probability distribution on the arms. Include an expert whose advice is
uniform in every round. Run Exp4 with $0<\gamma\le 1$ for $T$ rounds.

Write $w_i(t)$ for expert $i$'s weight before round $t$, $W_t=\sum_{i=1}^N w_i(t)$ and $q_i(t)=w_i(t)/W_t$.
Thus $W_1=N$ and $W_{T+1}$ is the total weight after the last update. Let $\hat x_j(t)$ be Exp4's importance
estimate for arm $j$ and $\hat y_i(t)=\sum_{j=1}^K\xi^i_j(t)\hat x_j(t)$ the estimated reward of expert $i$.
Put $\eta=\gamma/K$ and $e=\exp(1)$, and let $\ln$ denote the natural logarithm.

For every sequence of arms drawn and every expert $k\in\{1,\ldots,N\}$,

$$
\eta\sum_{t=1}^T \hat y_k(t)-\ln N
\le \ln\frac{W_{T+1}}{W_1}
\le \eta\sum_{t=1}^T\sum_{i=1}^N q_i(t)\hat y_i(t)
  +(e-2)\eta^2\sum_{t=1}^T\sum_{i=1}^N q_i(t)\hat y_i(t)^2.
$$

## Depends on

- [Oblivious adversarial bandits](../../multi-armed-bandits/oblivious-adversarial-bandits.md)
- [The Exp4 algorithm](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4.md)
- [Importance Estimate](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/importance-estimate.md)
- [Power series of the exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Quadratic upper bound for $e^x$ on $[0, 1]$ with constant $e - 2$](../../../../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/quadratic-upper-bound-for-e-x-on-the-unit-interval.md)
- [Linear lower bound for the exponential](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)

## Sources

- P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, [*The Nonstochastic Multiarmed Bandit Problem*](https://cesa-bianchi.di.unimi.it/Pubblicazioni/J18.pdf), SIAM Journal on Computing 32(1) (2002), 48–77, published text, Section 7, Theorem 7.1 and Figure 5, pp. 65–66 (setup and update), last display on p. 66 and first display on p. 67 (upper and lower bounds). Section 3, proof of Theorem 3.1, p. 54, gives the exponential inequalities used in the weight argument.
