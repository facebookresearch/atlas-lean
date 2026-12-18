# Pull-count bound for explore-then-commit on reward stacks

Let $k \ge 1$ and $m \ge 0$ be
integers and let $x_{s,j}$, $s \ge 1$, $j \in \{1, \dots, k\}$, be real numbers, the reward stacks
of the arms. Let $\hat\mu_j = \frac{1}{m} \sum_{s = 1}^{m} x_{s,j}$ be the mean of the first $m$
entries of the stack of arm $j$, taken to be $0$ when $m = 0$. Run explore-then-commit with
parameter $m$ (`etcArm`) on the stacks, the reward of each round being the next unused entry of
the stack of the arm it plays (`detRun`). Then for every horizon $n \ge 0$ and all arms $i$ and
$a$, the number $T_i(n)$ of rounds among the first $n$ that play arm $i$ (`pullCount`) satisfies
$T_i(n) \le m + (n - mk)$ if $\hat\mu_a \le \hat\mu_i$, and $T_i(n) \le m$ otherwise, where
$n - mk = 0$ when $n < mk$.

In Lean, arms and stack entries are counted from $0$: the stack entry `x s j` is $x_{s+1, j+1}$,
the mean $\hat\mu_{j+1}$ is `empMean (fun s ↦ x s j) m` (`UCB.empMean`), where $x / 0 = 0$ is
Lean's convention, and $n - mk$ is the truncated subtraction of natural numbers.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, doi:10.1017/9781108571401; read in the authors' online edition <https://tor-lattimore.com/downloads/book/book.pdf>, whose page numbers are given: Section 6.1, the proof of Theorem 6.1, (6.2) and the display after it, p. 92 (state the bound for the expected pull counts, with $a$ an optimal arm, for $1 \le m \le n/k$); the source does not state it on reward stacks.
