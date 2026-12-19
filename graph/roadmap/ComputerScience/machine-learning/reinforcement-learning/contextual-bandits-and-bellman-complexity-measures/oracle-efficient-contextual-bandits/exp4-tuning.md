# Tuning Exp4 to a bound on the best expert's return

Let $K,N,T$ be positive integers. In a $K$-armed oblivious adversarial bandit, fix a reward table
$x\in[0,1]^{T\times K}$ and $N$ sequences of expert advice before play. Each advice vector $\xi^i(t)$ is a
probability distribution on the arms, and one expert recommends the uniform distribution in every round.
Let $g$ be a known real upper bound on the best expert's return

$$
\tilde G_{\max}=\max_{1\le i\le N}\sum_{t=1}^T\sum_{j=1}^K\xi^i_j(t)x_j(t).
$$

The tuning problem is to choose Exp4's parameter $\gamma\in(0,1]$ using only $g,K,N$. Write
$G_{\mathrm{Exp4}}=\sum_{t=1}^T x_{a_t}(t)$ for the reward collected from the arms $a_t$ sampled by Exp4.
The expectation below is over its action law, $e=\exp(1)$ and $\ln$ is the natural logarithm.

## Expansion

- Find a settling source or a checked proof for a choice of $\gamma$ giving $\tilde G_{\max}-\mathbb E[G_{\mathrm{Exp4}}]\le 2\sqrt{(e-1)gK\ln N}$, including the choice $g=T$ for the horizon bound.
- Specify the choice separately when $g=0$ or $N=1$, so it never divides by zero or sets $\gamma=0$.

## Depends on

- [Oblivious adversarial bandits](../../multi-armed-bandits/oblivious-adversarial-bandits.md)
- [The Exp4 algorithm](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4.md)
- [Action law of a policy on a reward table](../../multi-armed-bandits/oblivious-adversarial-bandit-model/action-law.md)
- [Power series of the exponential function](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Expectation under a probability mass function](../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Expected regret of Exp4 against the best expert](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4-regret-against-the-best-expert.md)

## Sources

- P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, [*The Nonstochastic Multiarmed Bandit Problem*](https://cesa-bianchi.di.unimi.it/Pubblicazioni/J18.pdf), SIAM Journal on Computing 32(1) (2002), 48–77, published text, Section 7, pp. 65–66 (fixed advice, the order of the regret in terms of $g$, Theorem 7.1 for a given $\gamma$ and Figure 5). The explicit tuning in Section 3, Corollary 3.2, pp. 53–54, is for Exp3, not Exp4.
- P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, [*The non-stochastic multi-armed bandit problem*](https://cseweb.ucsd.edu/~yfreund/papers/bandits.pdf), authors' manuscript dated 18 November 2001, Section 7, pp. 20–21 (order of the regret, Theorem 7.1 and Figure 5). The fixed advice convention here follows the published version.
