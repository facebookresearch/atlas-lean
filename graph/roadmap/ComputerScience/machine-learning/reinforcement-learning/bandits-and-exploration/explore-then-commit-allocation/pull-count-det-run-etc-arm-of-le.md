# Pull counts of explore-then-commit during exploration

Let $k \ge 1$, $m \ge 0$ and
$n \le mk$ be integers, let $x_{s,j}$, $s \ge 1$, $j \in \{1, \dots, k\}$, be real numbers, the
reward stacks of the arms, and run explore-then-commit with parameter $m$ (`etcArm`) on the stacks,
the reward of each round being the next unused entry of the stack of the arm it plays (`detRun`).
Then for every arm $i$, the number $T_i(n)$ of rounds among the first $n$ that play arm $i$
(`pullCount`) is the number of $s \in \{1, \dots, n\}$ with $(s \bmod k) + 1 = i$, whatever the
stacks.

In Lean, arms are counted from $0$, the source's arm $i$ being $i - 1$, and the count is the number
of $t < n$ with `Fin.ofNat k (t + 1) = i`, that is with $(t + 1) \bmod k = i$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, doi:10.1017/9781108571401; read in the authors' online edition <https://tor-lattimore.com/downloads/book/book.pdf>, whose page numbers are given: Section 6.1, Algorithm 1, p. 92 (the choice $A_t = (t \bmod k) + 1$ of the rounds $t \le mk$); the source does not state the counts.
