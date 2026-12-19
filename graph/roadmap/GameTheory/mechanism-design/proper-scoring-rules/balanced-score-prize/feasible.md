# Exact feasible scales for a balanced score prize

Fix at least two contestants and
nonnegative reward scales $g_i$. Every score vector in the whole unit cube gives nonnegative shares
summing to one exactly when the baselines sum to one and each baseline covers the sum of the other
scales divided by $n-1$. Consequently some feasible baseline exists exactly when the scales sum to
at most one. A change to one's own score with other scores fixed changes one's winning probability
by its scale times the score change. (Informally, by linearity of expectation a positive scale then
ranks one's reports by expected own score; this consequence is not formalized here.) The cube
condition is distribution free and may be stronger than testing only score vectors realized by a
particular scoring rule.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, concerns proper scoring. The one-prize feasibility and incentive identities are proved here.
