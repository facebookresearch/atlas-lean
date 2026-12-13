# Explore-then-commit in an exploration round

Let $k \ge 1$, $m \ge 0$ and $t \ge 0$ be
integers with $t < mk$. After every history of $t$ rounds of a $k$-armed bandit, with arms in
$\{1, \dots, k\}$, explore-then-commit with parameter $m$ (`etcArm`) plays in round $t + 1$ the
arm $((t + 1) \bmod k) + 1$, whatever the arms and rewards of the history.

In Lean, arms are counted from $0$, the source's arm $i$ being $i - 1$, so that this arm is
$(t + 1) \bmod k$, written `Fin.ofNat k (t + 1)`.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, doi:10.1017/9781108571401; read in the authors' online edition <https://tor-lattimore.com/downloads/book/book.pdf>, whose page numbers are given: Section 6.1, Algorithm 1, p. 92 (the choice $A_t = (t \bmod k) + 1$ of the rounds $t \le mk$).
