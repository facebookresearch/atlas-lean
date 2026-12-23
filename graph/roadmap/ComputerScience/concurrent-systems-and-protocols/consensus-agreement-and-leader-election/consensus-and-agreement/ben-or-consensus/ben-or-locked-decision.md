# Decisions in a locked Ben-Or round

In Ben-Or's protocol with $n \ge 2$ processes and crash bound $0 \le f < n/2$, let a bit $v$ be locked for round $k \ge 1$. Every process that reaches the estimate update in round $k$ has decided $v$ in that round. Reaching the update means having executed the decision test, without necessarily having executed the update.

## Depends on

- [Strong adversary for Ben-Or's consensus protocol](ben-or-strong-adversary.md)
- [Ben-Or's randomized consensus protocol](ben-or-protocol.md)
- [Locked rounds in Ben-Or's protocol](ben-or-locked-round.md)

## Sources

- M. K. Aguilera and S. Toueg, [The correctness proof of Ben-Or’s randomized consensus algorithm](https://drive.google.com/file/d/1a8bmpcSlI8JqA0xb0_oPJBFh0JCA3Z0g/view), *Distributed Computing* 25 (2012) (published version, linked from the first author's homepage), §§2 and 4 (setting and protocol), §5, definition of reaching a line, and §5.1, Lemma 3 (Figure 1, lines 11 and 12).
