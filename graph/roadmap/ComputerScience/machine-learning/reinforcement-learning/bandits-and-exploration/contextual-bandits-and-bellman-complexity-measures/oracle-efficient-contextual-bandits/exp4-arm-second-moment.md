# Second moment of an Exp4 arm estimate

Fix positive integers $K$, $N$ and $T$. In an
[oblivious bandit](../../multi-armed-bandits/oblivious-adversarial-bandits.md), fix rewards $x_{t,j}\in[0,1]$ for
rounds $1\le t\le T$ and arms $1\le j\le K$. Fix also the advice of $N$ experts before play, one probability vector
on the arms per expert per round. Run [Exp4](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4.md)
with $0<\gamma\le 1$.

In round $t$, fix the [history](../../multi-armed-bandits/oblivious-adversarial-bandit-model/history.md) of earlier
arms and observed rewards, empty for $t=1$. Let $p_a$ be the probability that Exp4 plays arm $a$ at this history;
$p_a\ge\gamma/K>0$. For each arm $j$, write $\hat x_j(a)$ for its
[importance-weighted reward estimate](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/importance-estimate.md)
when arm $a$ is drawn: $x_{t,j}/p_j$ if $a=j$, and $0$ otherwise. Its second moment over this draw alone satisfies

$$
\sum_{a=1}^K p_a\,\hat x_j(a)^2 \le \frac{x_{t,j}}{p_j}.
$$

## Depends on

- [Oblivious adversarial bandits](../../multi-armed-bandits/oblivious-adversarial-bandits.md)
- [The Exp4 algorithm](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4.md)
- [History of play on a reward table](../../multi-armed-bandits/oblivious-adversarial-bandit-model/history.md)
- [Importance-weighted reward estimate](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/importance-estimate.md)

## Proof depends on

- [The Exp4 algorithm](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4.md)
- [Importance weighting is unbiased](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/sum-mul-importance-estimate.md)

## Sources

- ATLAS, *Exp4 regret for bandits with expert advice*, “Expansion”, second-moment bound (revision `2f8d162c6681c690a48b8b54104bcc46555379dc`).
  The reference there for Exp4 is P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire,
  [*The Nonstochastic Multiarmed Bandit Problem*](https://cseweb.ucsd.edu/~yfreund/papers/bandits.pdf),
  SIAM Journal on Computing 32(1) (2002), 48–77, Section 7, Theorem 7.1, authors' copy (not read; unverified).
