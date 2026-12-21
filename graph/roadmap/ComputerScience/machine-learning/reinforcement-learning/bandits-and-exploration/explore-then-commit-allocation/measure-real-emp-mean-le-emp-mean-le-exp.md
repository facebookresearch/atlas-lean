# Comparison of the empirical means of two arms in explore-then-commit

Let
$\nu = (P_1, \dots, P_k)$ be a stochastic $k$-armed bandit (`StochasticBandit`) whose reward laws
are $1$-subgaussian: for every arm $j$, the centred reward $x \mapsto x - \mu_j$, where $\mu_j$ is
the mean (`StochasticBandit.mean`) of arm $j$, has a sub-Gaussian moment-generating function
(`HasSubgaussianMGF`) with parameter $1$ under $P_j$. Let the reward stacks
$(X_{s,j})_{s \ge 1,\, 1 \le j \le k}$ be independent with $X_{s,j} \sim P_j$, that is, drawn from
the product law $\bigotimes_{s \ge 1} \bigotimes_{j=1}^k P_j$, and for $m \ge 0$ let
$\hat\mu_j(m) = (X_{1,j} + \dots + X_{m,j}) / m$ be the mean of the first $m$ entries of the
stack of arm $j$ (`UCB.empMean`), with $\hat\mu_j(0) = 0$. Then for all arms $a$ and $i$ such
that $\Delta = \mu_a - \mu_i \ge 0$ and every $m \ge 0$,

$$\mathbb{P}\big(\hat\mu_a(m) \le \hat\mu_i(m)\big) \le \exp\!\Big(-\frac{m \Delta^2}{4}\Big).$$

The source states the bound for $1 \le m \le n / k$, where $n$ is the horizon, an optimal arm
$a$ (its arm $1$) and the empirical means of the rewards that ETC receives from the two arms in
its $m k$ exploration rounds, and writes the event as
$\hat\mu_i - \mu_i - (\hat\mu_a - \mu_a) \ge \Delta$; it is proved here for the means of the
first $m$ entries of the two arms' reward stacks, for all arms $a$ and $i$ with
$\mu_i \le \mu_a$, $a = i$ included, and for every $m \ge 0$. In Lean, the arms
are `Fin k`, the source's arm $j$ being `j - 1`, a stack is `x : ℕ → Fin k → ℝ` with `x s j` the
entry $X_{s+1, j+1}$, the law of the stacks is `Measure.infinitePi fun _ ↦ Measure.pi ν.law`, the
probability is `Measure.real`, and $\hat\mu_j(0) = 0$ is Lean's `0 / 0 = 0`.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401; free online edition by the authors, <https://tor-lattimore.com/downloads/book/book.pdf>, Section 6.1: Theorem 6.1 (p. 92) and equation (6.3) in its proof (p. 93), page numbers of the free online edition (states the bound for a $1$-subgaussian bandit, an optimal arm $a$ and $1 \le m \le n / k$).
