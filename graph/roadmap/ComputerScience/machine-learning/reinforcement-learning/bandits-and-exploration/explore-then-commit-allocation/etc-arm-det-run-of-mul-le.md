# Explore-then-commit commits to the arm with the largest stack mean

Let $k \ge 1$ and
$m \ge 0$ be integers, let $x_{s,j}$, $s \ge 1$, $j \in \{1, \dots, k\}$, be real numbers, the
reward stacks of the arms, and run explore-then-commit with parameter $m$ (`etcArm`) on the stacks,
the reward of each round being the next unused entry of the stack of the arm it plays (`detRun`).
Let $\hat\mu_j = \frac{1}{m} \sum_{s = 1}^{m} x_{s,j}$ be the mean of the first $m$ entries of the
stack of arm $j$, taken to be $0$ when $m = 0$. Then for every $t \ge mk$, the arm played in round
$t + 1$ is the least arm at which the mean is largest,
$\min \{ j : \hat\mu_j = \max_{1 \le l \le k} \hat\mu_l \}$.

In Lean, arms and stack entries are counted from $0$: the stack entry `x s j` is $x_{s+1, j+1}$, the
mean $\hat\mu_{j+1}$ is `empMean (fun s ↦ x s j) m` (`UCB.empMean`), where $x / 0 = 0$ is Lean's
convention, and the least maximizer is the first maximizer of these means in the list
$0, 1, \dots, k - 1$, `((List.finRange k).argmax fun j ↦ empMean (fun s ↦ x s j) m).getD 0`.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, doi:10.1017/9781108571401; read in the authors' online edition <https://tor-lattimore.com/downloads/book/book.pdf>, whose page numbers are given: Section 6.1, Algorithm 1, p. 92, and the proof of Theorem 6.1, p. 92, before (6.2) (state that every round after the first $mk$ plays one arm whose mean reward over those rounds is largest, with ties broken arbitrarily, for $1 \le m \le n/k$); the least maximizing arm is taken here, and the source does not state it on reward stacks.
