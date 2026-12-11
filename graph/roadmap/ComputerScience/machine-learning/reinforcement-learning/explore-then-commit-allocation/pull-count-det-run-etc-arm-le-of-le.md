# Pull-count bound for explore-then-commit during exploration

Let $k \ge 1$, $m \ge 0$ and
$n \le mk$ be integers, let $x_{s,j}$, $s \ge 1$, $j \in \{1, \dots, k\}$, be real numbers, the
reward stacks of the arms, and run explore-then-commit with parameter $m$ (`etcArm`) on the stacks,
the reward of each round being the next unused entry of the stack of the arm it plays (`detRun`).
Then for every arm $i$, the number $T_i(n)$ of rounds among the first $n$ that play arm $i$
(`pullCount`) is at most $m$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, doi:10.1017/9781108571401; read in the authors' online edition <https://tor-lattimore.com/downloads/book/book.pdf>, whose page numbers are given: Section 6.1, the proof of Theorem 6.1, p. 92, before (6.2) (states that the first $mk$ rounds play each action exactly $m$ times, for $1 \le m \le n/k$); the source does not state the bound for the horizons $n \le mk$.
