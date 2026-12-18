# Pull counts of explore-then-commit on reward stacks

Let $k \ge 1$ and $m \ge 0$ be
integers and let $x_{s,j}$, $s \ge 1$, $j \in \{1, \dots, k\}$, be real numbers, the reward stacks
of the arms. Let $\hat\mu_j = \frac{1}{m} \sum_{s = 1}^{m} x_{s,j}$ be the mean of the first $m$
entries of the stack of arm $j$, taken to be $0$ when $m = 0$, and let
$c = \min \{ j : \hat\mu_j = \max_{1 \le l \le k} \hat\mu_l \}$ be the least arm at which the
mean is largest. Run explore-then-commit with parameter $m$ (`etcArm`) on the stacks,
the reward of each round being the next unused entry of the stack of the arm it plays (`detRun`).
Then for every horizon $n \ge mk$ and every arm $i$, the number $T_i(n)$ of rounds among the first
$n$ that play arm $i$ (`pullCount`) is $m + (n - mk)$ if $i = c$, and $m$ otherwise.

In Lean, arms and stack entries are counted from $0$: the stack entry `x s j` is $x_{s+1, j+1}$,
the mean $\hat\mu_{j+1}$ is `empMean (fun s ↦ x s j) m` (`UCB.empMean`), where $x / 0 = 0$ is
Lean's convention, and $c - 1$ is the first maximizer of these means in the list
$0, 1, \dots, k - 1$, `((List.finRange k).argmax fun j ↦ empMean (fun s ↦ x s j) m).getD 0`.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, doi:10.1017/9781108571401; read in the authors' online edition <https://tor-lattimore.com/downloads/book/book.pdf>, whose page numbers are given: Section 6.1, the proof of Theorem 6.1, p. 92, before (6.2) and the equality in (6.2) (state that the first $mk$ rounds play each arm $m$ times and every later round one arm maximizing the mean reward of those rounds, so that $E[T_i(n)] = m + (n - mk) P(A_{mk+1} = i)$, for $1 \le m \le n/k$); the source does not state the counts on reward stacks.
