# Arm chosen by explore-then-commit

Let $k \ge 1$ and $m \ge 0$ be integers, and consider a
history $(a_1, x_1, \dots, a_t, x_t)$ of $t \ge 0$ rounds of a $k$-armed bandit, with arms in
$\{1, \dots, k\}$. When $t \ge mk$, for each arm $i$ let $T_i(mk)$ be the number of rounds
$s \le mk$ with $a_s = i$ and let $\hat\mu_i(mk) = \frac{1}{T_i(mk)} \sum_{s \le mk,\ a_s = i} x_s$
be the mean of the rewards of arm $i$ in the first $mk$ rounds, taken to be $0$ when
$T_i(mk) = 0$. The arm chosen by explore-then-commit with parameter $m$ in round $t + 1$ is
$((t + 1) \bmod k) + 1$ when $t + 1 \le mk$, and otherwise the least arm at which the mean is
largest, $\min \{ i : \hat\mu_i(mk) = \max_{1 \le j \le k} \hat\mu_j(mk) \}$.

This is the source's Algorithm 1 with its ties broken toward the least arm. The parameter $m = 0$
is allowed: no round then explores.

In Lean, arms and rounds are counted from $0$, the source's arm $i$ being $i - 1$: applied to the
history `h : History k t` of the first $t$ rounds, `etcArm m h` is the arm of round $t + 1$, which
for $t < mk$ is the arm $(t + 1) \bmod k$, written `Fin.ofNat k (t + 1)`. The mean is
`rewardSum i h' / pullCount i h'` (`UCB.rewardSum`, `pullCount`) on the first $mk$ rounds `h'` of
`h`, where $x / 0 = 0$ is Lean's convention, and the least maximizer of the means `v` is
`((List.finRange k).argmax v).getD 0`, the first maximizer of `v` in the list $0, 1, \dots, k - 1$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, doi:10.1017/9781108571401; read in the authors' online edition <https://tor-lattimore.com/downloads/book/book.pdf>, whose page numbers are given: Section 6.1, Algorithm 1, p. 92 (defines the choice for a natural number $m$ and breaks ties in the argmax arbitrarily); the least maximizing arm is taken here.
