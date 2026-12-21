# Regret bound for sparse-sampling corticostriatal learning

Let $\nu$ be a
[stochastic $A$-armed bandit](../../../../ComputerScience/machine-learning/reinforcement-learning/bandits-and-exploration/multi-armed-bandits/canonical-bandit-model/stochastic-bandit.md),
$A \ge 1$, whose rewards lie in $[0, 1]$ almost surely under every reward law, with
[means](../../../../ComputerScience/machine-learning/reinforcement-learning/bandits-and-exploration/multi-armed-bandits/canonical-bandit-model/mean.md)
$\mu_a$. Let $a_0$ be an arm and $\Delta > 0$ and $D$ real numbers such that every other arm $a$ has gap
$\Delta_a = \mu_{a_0} - \mu_a$ with $\Delta \le \Delta_a \le D \Delta$. Let $M \ge 1$ and $T$ be natural numbers, and
set $L = \log(2 A T D \Delta^2 \log T)$ and $c = 16 L / \Delta$, where $\log$ is the
[real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
($\log x = \log \lvert x \rvert$ for $x \ne 0$, and $\log 0 = 0$). Consider the algorithm with $M$ weights per arm,
initialised at $\bar V_{a,m} = c\, m / M$ for $m = 1, \dots, M$, and learning rates $\eta(n) = 1 / (1 + n)$: at each
trial,

1. each arm samples one of its weights uniformly at random, independently of the other arms;
2. the arm with the largest sample is chosen, the least such arm on ties; and
3. each weight $v$ of the chosen arm becomes $v + \eta(N)(r - v)$, where $r$ is the reward and $N$ the number of trials
   so far in which the arm was chosen, this one included.

Then its
[regret](../../../../ComputerScience/machine-learning/reinforcement-learning/bandits-and-exploration/multi-armed-bandits/canonical-bandit-model/regret.md)
after $T$ trials satisfies

$$
R_T \le \sqrt{324 A T D L} \quad \text{if } 2 A T D \Delta^2 \log T \ge e, \qquad\text{and}\qquad
R_T \le 18 \sqrt{D (2 + \log_2 D)} \sqrt{A T \log(A T)},
$$

where $\log_2 D = \log D / \log 2$ and $\sqrt{\cdot}$ is the
[real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
($\sqrt{x} = 0$ for $x < 0$).

## Remarks

**The source's statement is corrected here.** Its Theorem 2 (p. 17): with K = 1,
$\bar V^{alm/bg}_{a,m} = Cm/M$ for every a ∈ [A] and m ∈ [M], where $C = 16 \log(2ATD\Delta_2^2 \log T)/\Delta_2$,
and $\eta_{(t)} = 1/(1+t)$ for every t ∈ [T], the algorithm's regret is at most
$\sqrt{324ATD \log(2ATD\Delta_2^2 \log T)}$. Just before it, the source lets action 1 be the optimal action, which
loses no generality, and sets $\Delta_i = \mu_1 - \mu_i$ and $D = \Delta_1/\Delta_2$ (p. 17), so that $\Delta_1 = 0$; $D$ is
read here as the ratio of the largest gap to the smallest gap $\Delta_2$, which is what the proof uses ((4.33)–(4.34)).
The source states no condition on $T$, but its explicit bound needs one, and the condition
$2 A T D \Delta^2 \log T > 1$, which makes the logarithms positive, does not suffice: for $A = 2$ Bernoulli arms with
means $1$ (the first arm) and $1 - \Delta$, $D = 1$, $T = 2$, $2 A T D \Delta^2 \log T = e^{10^{-6}}$ and $M = 50$, the
expected regret is about $0.35$, while $\sqrt{324 A T D L} = 0.036$. The step (4.35) of the proof needs $L$ bounded
below, and the explicit bound is stated here under $2 A T D \Delta^2 \log T \ge e$, which gives $L \ge 1$. With it the
constants $81$ of (4.35) and $324$ of the theorem hold, the proof taking $48 D L / \Delta_a^2$ instead of
$64 D L / \Delta_a^2$ as the number of choices of arm $a$ after which, on the concentration event used in the proof
(for every $1 \le n \le T - 1$, the mean of the first $n$ rewards of arm $a$ is at most $\mu_a + \sqrt{L / n}$), arm
$a$ is no longer sampled above $\mu_{a_0} - \Delta_a / 2$.

**The bound for every $T$.** The second bound has the form $C \sqrt{A T \log(A T)}$ of the source's Theorem 1 (p. 6),
by which, after T trials of a static A-AFC task, the algorithm's regret is at most $C\sqrt{AT \log(AT)}$ for a constant
C, with a constant that depends only on $D$, and it holds for every $T$: when $2 A T D \Delta^2 \log T < e$, the
regret is below it, being $0$ with a single arm and otherwise at most $T$ and at most $T D \Delta$.

**The source's setting.** The source's model is an $A$-armed Bernoulli bandit, a static $A$-alternative forced-choice
task in which choosing action $a$ gives reward $1$ with probability $\mu_a$ and $0$ otherwise, a special case of rewards
in $[0, 1]$. It takes $\Delta = \Delta_2$, the gap between the best and the second-best action, and
$D = \Delta_{\max} / \Delta_2$; any $\Delta$ and $D$ with $\Delta \le \Delta_a \le D \Delta$ will do. The regret is the
expected total reward of always choosing the best action minus that of the algorithm,
$\mathbb E\big[\sum_{t=1}^{T} (\mu_{a_0} - \mu_{a_t})\big]$, which is $\sum_a \Delta_a\, \mathbb E[N_{T,a}]$ with
$N_{T,a}$ the number of choices of $a$ ((4.36)).

**Sparsity $K = 1$ only.** In the source's algorithm, basic CogLink (Results, (2.6)–(2.8), p. 5, and Algorithm 1,
p. 17), arm $a$ is represented by $M$ corticostriatal weights. At each trial, sparse premotor activity selects, for each
arm, a uniformly random set of $K$ of its weights and forms their average, so that the value belief of the arm is the
uniform distribution over averages of $K$ weights. The motor stage chooses the arm with the largest sample (winner take
all), and each weight of the chosen arm is updated by its own reward prediction error, as above. Its Theorem 2 takes
$K = 1$, the case stated above; larger $K$ averages more weights and narrows the value belief.

**The weights.** With $\eta(n) = 1/(1 + n)$, after $n$ choices of arm $a$ with rewards $r_1, \dots, r_n$, its $m$-th
weight is $(\bar V_{a,m} + r_1 + \dots + r_n)/(n + 1)$, which is $c\, m / M$ for $n = 0$ ((4.19)). After $n \ge 1$
choices it is $\frac{n}{n+1}\, \hat\mu_a + \frac{c\, m}{M (n + 1)}$, where $\hat\mu_a$ is the mean of these rewards.
Sampling a uniformly random weight thus adds to a shrunk empirical mean a random offset $c\, m / (M (n + 1))$, which for
$L > 0$ is an optimism bonus of size up to $c / (n + 1)$ and plays the role of the posterior spread in Thompson
sampling: rarely chosen arms keep wide value beliefs and are explored, often chosen ones concentrate and are exploited.

**Optimality.** The source notes (p. 6), citing its reference 25, that a proved lower bound rules out any algorithm
with regret below $\Theta(\sqrt{AT})$, so that its algorithm, off by a log factor only, is close to optimal in regret.
For a fixed $D$, the bound $C \sqrt{A T \log(A T)}$ exceeds $\sqrt{A T}$ by a
factor $C \sqrt{\log(A T)}$. It is not a uniform worst-case bound: its constant grows with $D$, and the initial weights
use $\Delta$ and $D$.

**The formal statement.** Arms are counted from $0$ and the weight $m$ is stored as $m - 1$. The regret is taken under
the canonical bandit model, the expected pseudo-regret $T \mu_{a_0} - \mathbb E\big[\sum_{t \le T} X_t\big]$,
$\mu_{a_0}$ being the largest mean.

## Sources

- M. B. Wang, N. Lynch and M. M. Halassa, "The neural basis for uncertainty processing in hierarchical decision
  making", Nature Communications 16, 9096 (2025), <https://doi.org/10.1038/s41467-025-63994-y>, PMCID PMC12531367:
  Results, Eqs. (2.5)–(2.8) (p. 5), the task, the regret and the algorithm, and Theorem 1 with the remark on
  optimality (p. 6); Methods, "The regret of the algorithm is nearly optimal", Algorithm 1 and Theorem 2 (p. 17), with
  its proof, Eqs. (4.15)–(4.38) (pp. 17–19).
