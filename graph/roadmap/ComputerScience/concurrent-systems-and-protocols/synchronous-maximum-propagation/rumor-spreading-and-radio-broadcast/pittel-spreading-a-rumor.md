# Pittel's theorem: push rumor spreading takes log₂ n + ln n + O(1) rounds

When each informed person among $n$ passes a rumor to a uniformly random person in every round, the number $S_n$ of rounds until everyone is informed satisfies $S_n = \log_2 n + \ln n + O(1)$ in probability, sharpening the Frieze–Grimmett asymptotic $S_n / (\log_2 n + \ln n) \to 1$.

**Theorem (Pittel, 1987).** Fix $n \ge 2$ people, one of whom initially knows a rumor. In each stage $t = 1, 2, \dots$, every person who already knows the rumor (a *knower*) communicates it to a person chosen uniformly at random among the other $n - 1$ people (no self-calls; this is the primary model of the source), independently of all other past and present choices. The events that different uninformed people are reached in a stage are not independent, since the knowers' choices are shared among them. Let $S_n$ be the number of stages until everybody knows the rumor. Then $S_n = \log_2 n + \ln n + O(1)$ in probability (not deterministically, and without claiming convergence of $S_n - \log_2 n - \ln n$ to a single limit distribution), meaning that for every $\varepsilon > 0$ there are constants $C$ and $n_0$ such that

$$
\Pr\big[\, |S_n - \log_2 n - \ln n| \le C \,\big] \ge 1 - \varepsilon \quad \text{for all } n \ge n_0 .
$$

## Expansion

Let $I(t)$ be the number of knowers after $t$ stages. While $I(t)$ is small, almost every call reaches an uninformed person, so $I(t)$ roughly doubles each stage and about $\log_2 n$ stages bring it to a constant fraction of $n$. Once most people are informed, each uninformed person stays uninformed in a stage with probability about $(1 - 1/n)^{I(t)} \approx e^{-I(t)/n}$, so the uninformed fraction shrinks by a factor of about $1/e$ per stage, and about $\ln n$ further stages remove the last uninformed people. The proof makes this precise by showing that, with high probability, $I(t)$ tracks the deterministic recursion $I(t+1) = n - (n - I(t)) e^{-I(t)/n}$, $t \ge 0$, with errors small enough to accumulate only $O(1)$ stages overall, and by separate estimates for the beginning and the end of the process.

Key unstated prerequisites needed before this node is ready for formalization:

- The probability model of the push process: the source's convention for the random choice of the called person (in particular whether a knower may call itself or another knower), and independence across knowers and stages.
- Convergence in probability and the notion of a sequence of random variables that is bounded in probability, which the $O(1)$ term expresses.
- Concentration bounds for sums of independent indicators, to compare $I(t)$ with the deterministic recursion in each stage.
- The analysis of the recursion $I(t+1) = n - (n - I(t)) e^{-I(t)/n}$: its doubling phase, its exponential-decay phase, and the number of steps each takes.

## Depends on

None.

## Proof depends on

None.

## Sources

- Boris Pittel, "On spreading a rumor", SIAM Journal on Applied Mathematics 47(1) (1987), 213–223, [https://doi.org/10.1137/0147013](https://doi.org/10.1137/0147013) (main theorem, stated in the abstract).
