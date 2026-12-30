# Expected regret of Exp4 tuned to a reward bound

Fix positive integers $K$ and $N$ and a real number $g\ge 0$. There is a mixing parameter $\gamma\in(0,1]$ for
[Exp4](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4.md), chosen using only $K$, $N$ and $g$,
with the following guarantee.

For any nonnegative integer horizon $T$, consider an
[oblivious bandit](../../multi-armed-bandits/oblivious-adversarial-bandits.md) with $K$ arms. Before play, fix
rewards $x_{t,j}\in[0,1]$ for rounds $1\le t\le T$ and arms $1\le j\le K$, and the advice of $N$ experts.
In round $t$ each expert $i$ announces a probability vector $\xi^i_t$ on the arms, with $\xi^i_{t,j}$ the probability
assigned to arm $j$. The learner then draws arm $A_t$ and observes only $x_{t,A_t}$. Suppose some fixed expert
assigns every arm probability $1/K$ in every round and the best single expert's expected total reward satisfies

$$
G_{\max}=\max_{1\le i\le N}\sum_{t=1}^T\sum_{j=1}^K \xi^i_{t,j}\,x_{t,j}\le g.
$$

Then the expected regret against the best expert satisfies

$$
G_{\max}-\mathbb E\!\left[\sum_{t=1}^T x_{t,A_t}\right]
\le 2\sqrt{e-1}\,\sqrt{gK\ln N}.
$$

The [expectation](../../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect.md)
is over the [action law](../../multi-armed-bandits/oblivious-adversarial-bandit-model/action-law.md) of Exp4 with
parameter $\gamma$ on this table. Here $e=\exp(1)$, $\ln$ is the natural logarithm and the square roots are
nonnegative. Taking $g=T$ gives the rate $O(\sqrt{TK\ln N})$. The parameter is still required to be positive
when $N=1$ or $g=0$, for which the bound is zero. At $T=0$ both reward sums are empty.

## Depends on

- [The Exp4 algorithm](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4.md)
- [Oblivious adversarial bandits](../../multi-armed-bandits/oblivious-adversarial-bandits.md)
- [Action law of a policy on a reward table](../../multi-armed-bandits/oblivious-adversarial-bandit-model/action-law.md)
- [Expectation under a probability mass function](../../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect.md)
- [Power series of the exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Expected regret of Exp4 against the best expert](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4-regret-against-the-best-expert.md)
- [Nonnegativity of expectation](../../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect-nonneg.md)
- [The Exp4 algorithm](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4.md)
- [Expectation on a finite type](../../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect-eq-sum.md)

## Sources

- ATLAS, *Exp4 regret for bandits with expert advice*, Theorem (Exp4), final paragraph on tuning (revision `2f8d162c6681c690a48b8b54104bcc46555379dc`).
  The reference there for the fixed-parameter bound is P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire,
  [*The Nonstochastic Multiarmed Bandit Problem*](https://cseweb.ucsd.edu/~yfreund/papers/bandits.pdf),
  SIAM Journal on Computing 32(1) (2002), 48–77, Section 7, Theorem 7.1, authors' copy (not read; unverified).
