# Lucky epochs in Ben-Or's protocol

In Ben-Or's protocol with $n \ge 2$ processes and crash bound $0 \le f < n/2$, epoch $r \ge 1$ comprises rounds $k=2r$ and $k+1$. Round $1$ belongs to no epoch. For each round $j \ge 1$, let $\tau_j$ be the first tick at which any process has collected $n-f$ proposals for round $j$.

For a toss in either round of the epoch at time $t \ge \tau_k$, the *favourable bit* is specified using the history available before that toss:

- If a bit $v$ has a round $k$ majority at $\tau_k$, use $v$ throughout the epoch.
- Otherwise use $0$ for $t < \tau_{k+1}$. At $t \ge \tau_{k+1}$ use $0$ if $0$ has a round $k+1$ majority at $\tau_{k+1}$, and $1$ otherwise.

The epoch is *lucky* if every toss actually made in its two rounds gives the favourable bit for its time. The condition is vacuous if there are no tosses in the epoch.

## Depends on

- [Strong adversary for Ben-Or's consensus protocol](ben-or-strong-adversary.md)
- [Ben-Or's randomized consensus protocol](ben-or-protocol.md)
- [Round majorities in Ben-Or's protocol](ben-or-round-majority.md)

## Proof depends on

- [Correct processes start every Ben-Or round](ben-or-progress.md)

## Sources

- M. K. Aguilera and S. Toueg, [The correctness proof of Ben-Or’s randomized consensus algorithm](https://drive.google.com/file/d/1a8bmpcSlI8JqA0xb0_oPJBFh0JCA3Z0g/view), *Distributed Computing* 25 (2012) (published version, linked from the first author's homepage), §§2 and 4 (setting and protocol), §5.2, definitions between Lemmas 5 and 6, footnote 5 and Figure 2 (including the time of evaluation).
