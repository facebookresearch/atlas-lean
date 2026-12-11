# Explore-then-commit in a commitment round

Let $k \ge 1$, $m \ge 0$ and $t \ge mk$ be
integers, and consider a history $(a_1, x_1, \dots, a_t, x_t)$ of $t$ rounds of a $k$-armed bandit,
with arms in $\{1, \dots, k\}$. For each arm $i$ let $T_i(mk)$ be the number of rounds $s \le mk$
with $a_s = i$ and $\hat\mu_i(mk) = \frac{1}{T_i(mk)} \sum_{s \le mk,\ a_s = i} x_s$, taken to be
$0$ when $T_i(mk) = 0$. Then explore-then-commit with parameter $m$ (`etcArm`) plays in round
$t + 1$ the least arm at which the mean is largest,
$\min \{ i : \hat\mu_i(mk) = \max_{1 \le j \le k} \hat\mu_j(mk) \}$, which depends only on the
first $mk$ rounds of the history.

In Lean, arms are counted from $0$, the source's arm $i$ being $i - 1$; the mean is
`rewardSum i h' / pullCount i h'` (`UCB.rewardSum`, `pullCount`) on the first $mk$ rounds `h'` of
the history, where $x / 0 = 0$ is Lean's convention, and the least maximizer of the means `v` is
`((List.finRange k).argmax v).getD 0`, the first maximizer of `v` in the list $0, 1, \dots, k - 1$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, doi:10.1017/9781108571401; read in the authors' online edition <https://tor-lattimore.com/downloads/book/book.pdf>, whose page numbers are given: Section 6.1, Algorithm 1, p. 92 (the choice $A_t = \operatorname{argmax}_i \hat\mu_i(mk)$ of the rounds $t > mk$, with ties broken arbitrarily); the least maximizing arm is taken here.
