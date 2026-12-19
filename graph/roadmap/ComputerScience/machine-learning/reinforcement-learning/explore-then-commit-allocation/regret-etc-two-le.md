# Regret of explore-then-commit with two arms

Let $\nu = (P_1, P_2)$ be a stochastic
two-armed bandit (`StochasticBandit`) whose reward laws are $1$-subgaussian: for each arm $i$, the
centred reward $x \mapsto x - \mu_i$, where $\mu_i$ is the mean (`StochasticBandit.mean`) of arm
$i$, has a sub-Gaussian moment-generating function (`HasSubgaussianMGF`) with parameter $1$ under
$P_i$. Suppose that the gap $\Delta = |\mu_1 - \mu_2|$ is positive. For every horizon $n \ge 0$,
let

$$m = \max\Big\{1, \Big\lceil \frac{4}{\Delta^2} \log \frac{n \Delta^2}{4} \Big\rceil_+\Big\}$$

(`tunedBudget`), where $\lceil x \rceil_+$ is the least natural number $j$ with $x \le j$ and
$\log$ is the natural logarithm with $\log 0 = 0$. Then the regret (`regret`) $R_n$ over $n$
rounds of explore-then-commit with parameter $m$ (`etc`) on $\nu$ satisfies

$$R_n \le \min\{n \Delta, \Delta + \frac{4}{\Delta} (1 + \max\{0, \log \frac{n \Delta^2}{4}\})\}.$$

The source states it with the first arm optimal; here either arm may be optimal. For $n = 0$,
$\log 0 = 0$ is Lean's convention, so that $m = 1$. In Lean, the arms are `Fin 2`, the source's
arm $i$ being `i - 1`, $\lceil x \rceil_+$ is `Nat.ceil` and $\log$ is `Real.log`.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401; authors' online edition <https://tor-lattimore.com/downloads/book/book.pdf>, Section 6.1, equations (6.5) and (6.6), p. 93 (state the bound for every $n$, for $k = 2$ with the first arm optimal and $m$ chosen as in (6.5)).
