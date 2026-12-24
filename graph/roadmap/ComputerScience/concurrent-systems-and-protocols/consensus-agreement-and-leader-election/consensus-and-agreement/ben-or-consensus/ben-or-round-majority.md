# Round majorities in Ben-Or's protocol

In Ben-Or's protocol with $n \ge 2$ processes and crash bound $0 \le f < n/2$, fix a round $k \ge 1$ and a clock tick $t$. A bit $v$ has a *round $k$ majority at $t$* if more than $n/2$ distinct processes have entered round $k$ by $t$ with estimate $v$. The count concerns estimates on entry, not current estimates at $t$.

## Depends on

- [Strong adversary for Ben-Or's consensus protocol](ben-or-strong-adversary.md)
- [Ben-Or's randomized consensus protocol](ben-or-protocol.md)
- [Locked rounds in Ben-Or's protocol](ben-or-locked-round.md)

## Sources

- M. K. Aguilera and S. Toueg, [The correctness proof of Ben-Or’s randomized consensus algorithm](https://drive.google.com/file/d/1a8bmpcSlI8JqA0xb0_oPJBFh0JCA3Z0g/view), *Distributed Computing* 25 (2012) (published version, linked from the first author's homepage), §§2 and 4 (setting and protocol), §5.2, definition of $k$-major following Corollary 4 and footnote 4.
