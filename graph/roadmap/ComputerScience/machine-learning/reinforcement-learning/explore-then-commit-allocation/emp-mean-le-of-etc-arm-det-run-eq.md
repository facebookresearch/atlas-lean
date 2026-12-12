# The committed arm of explore-then-commit has the largest stack mean

Let $k \ge 1$ and
$m \ge 0$ be integers, let $x_{s,j}$, $s \ge 1$, $j \in \{1, \dots, k\}$, be real numbers, the
reward stacks of the arms, and run explore-then-commit with parameter $m$ (`etcArm`) on the stacks,
the reward of each round being the next unused entry of the stack of the arm it plays (`detRun`).
Let $\hat\mu_j = \frac{1}{m} \sum_{s = 1}^{m} x_{s,j}$ be the mean of the first $m$ entries of the
stack of arm $j$, taken to be $0$ when $m = 0$. Let $t \ge mk$ and let $i$ be the arm played in
round $t + 1$. Then $\hat\mu_a \le \hat\mu_i$ for every arm $a$.

In Lean, arms and stack entries are counted from $0$: the stack entry `x s j` is $x_{s+1, j+1}$ and
the mean $\hat\mu_{j+1}$ is `empMean (fun s ↦ x s j) m` (`UCB.empMean`), where $x / 0 = 0$ is Lean's
convention.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, doi:10.1017/9781108571401; read in the authors' online edition <https://tor-lattimore.com/downloads/book/book.pdf>, whose page numbers are given: Section 6.1, the proof of Theorem 6.1, (6.2), p. 92 (bounds the probability that $A_{mk+1} = i$ by that of $\hat\mu_i(mk) \ge \max_{j \ne i} \hat\mu_j(mk)$, for $1 \le m \le n/k$); the source does not state it on reward stacks.
