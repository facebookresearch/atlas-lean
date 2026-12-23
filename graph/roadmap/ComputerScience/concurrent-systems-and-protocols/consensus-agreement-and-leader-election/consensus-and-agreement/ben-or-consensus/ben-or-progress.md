# Correct processes start every Ben-Or round

In Ben-Or's protocol with $n \ge 2$ processes and crash bound $0 \le f < n/2$, each correct process starts round $k$ for every integer $k \ge 1$. This includes rounds after the process has decided.

## Depends on

- [Strong adversary for Ben-Or's consensus protocol](ben-or-strong-adversary.md)
- [Ben-Or's randomized consensus protocol](ben-or-protocol.md)
- [Locked rounds in Ben-Or's protocol](ben-or-locked-round.md)

## Sources

- M. K. Aguilera and S. Toueg, [The correctness proof of Ben-Or’s randomized consensus algorithm](https://drive.google.com/file/d/1a8bmpcSlI8JqA0xb0_oPJBFh0JCA3Z0g/view), *Distributed Computing* 25 (2012) (published version, linked from the first author's homepage), §§2 and 4 (setting and protocol), §5, definition of starting a round, and §5.2, Lemma 4.
