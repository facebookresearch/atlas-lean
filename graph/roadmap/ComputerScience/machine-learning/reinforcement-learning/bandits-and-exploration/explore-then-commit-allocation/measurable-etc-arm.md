# The arm chosen by explore-then-commit is measurable

Let $k \ge 1$, $m \ge 0$ and
$t \ge 0$ be integers. The arm chosen by explore-then-commit with parameter $m$ (`etcArm`) after a
history of $t$ rounds is a measurable function of the history, for the σ-algebra of the histories
(`History`) and the discrete σ-algebra on the arms.

In Lean, `measurable_etcArm m t` is about the histories of the first $t$ rounds, after which
explore-then-commit chooses the arm of round $t + 1$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, doi:10.1017/9781108571401; read in the authors' online edition <https://tor-lattimore.com/downloads/book/book.pdf>, whose page numbers are given: Section 6.1, Algorithm 1, p. 92 (defines the arm); the source does not state its measurability.
