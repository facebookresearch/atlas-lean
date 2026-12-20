# Exp4 regret for bandits with expert advice

Exp4, which runs exponential weights over experts with importance-weighted reward estimates, has regret $O(\sqrt{T K \ln N})$ against the best of $N$ experts in the adversarial bandit problem with expert advice.

**Theorem (Exp4).** In the adversarial $K$-armed bandit problem with $N$ experts, at each round $t \le T$ every expert $i$ announces a probability vector $\xi^i_t$ over the arms, an adversary fixes rewards $x_t \in [0, 1]^K$ in advance (obliviously), the learner draws an arm $a_t$ and observes only $x_{t, a_t}$. Exp4 with parameter $\gamma \in (0, 1]$ keeps expert weights $w_{i,t}$, plays

$$
p_{t, j} = (1 - \gamma) \sum_{i=1}^{N} \frac{w_{i,t}}{\sum_{l} w_{l,t}} \xi^i_{t,j} + \frac{\gamma}{K},
$$

forms importance-weighted estimates $\hat x_{t, j} = x_{t, j} \mathbf{1}\{a_t = j\} / p_{t, j}$, and updates $w_{i, t+1} = w_{i,t} \exp\bigl( \gamma \langle \xi^i_t, \hat x_t \rangle / K \bigr)$. If some expert recommends the uniform distribution, then for every $T$ and every reward sequence,

$$
G_{\max} - \mathbb{E}[G_{\mathrm{Exp4}}] \le (e - 1) \gamma G_{\max} + \frac{K \ln N}{\gamma},
$$

where $G_{\max} = \max_i \sum_t \langle \xi^i_t, x_t \rangle$. With $\gamma$ tuned to an upper bound $g \ge G_{\max}$, the expected regret is at most $2 \sqrt{e - 1} \sqrt{g K \ln N}$, which is $O(\sqrt{T K \ln N})$ for $g = T$.

## Expansion

The analysis is the Exp3 potential argument lifted to experts: the log of the total weight increases by at least the estimated reward of the mixture minus a second-order term, which is bounded using $\mathbb{E}[\hat x_{t,j}^2] \le x_{t,j} / p_{t,j}$ and $p_{t,j} \ge \gamma / K$; comparing with the weight of the best expert gives the bound. Pages needed: importance-weighted reward estimates and their unbiasedness, the second-moment bound, the potential inequality using $e^x \le 1 + x + (e-2)x^2$ on $[0,1]$, and the tuning of $\gamma$.

## Depends on

- [Exp3 with uniform mixing: weak regret $(e-1)\gamma G_{\max} + K \ln K/\gamma$](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/exp3-gamma-weak-regret.md)

## Proof depends on

- [Exp3 with uniform mixing: weak regret $(e-1)\gamma G_{\max} + K \ln K/\gamma$](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/exp3-gamma-weak-regret.md)

## Sources

- P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The nonstochastic multiarmed bandit problem*, SIAM Journal on Computing 32(1), 48-77, 2002, Section 7, Theorem 7.1 (algorithm Exp4); numbering as in the authors' copy. [cseweb.ucsd.edu](https://cseweb.ucsd.edu/~yfreund/papers/bandits.pdf)
