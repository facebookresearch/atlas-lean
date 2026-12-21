# Correct processes decide in a locked Ben-Or round

In Ben-Or's protocol with $n \ge 2$ processes and crash bound $0 \le f < n/2$, if a bit $v$ is locked for round $k \ge 1$, then all correct processes decide $v$ in that round.

## Depends on

- [Strong adversary for Ben-Or's consensus protocol](ben-or-strong-adversary.md)
- [Ben-Or's randomized consensus protocol](ben-or-protocol.md)
- [Locked rounds in Ben-Or's protocol](ben-or-locked-round.md)

## Proof depends on

- [Decisions in a locked Ben-Or round](ben-or-locked-decision.md)
- [Correct processes start every Ben-Or round](ben-or-progress.md)

## Sources

- M. K. Aguilera and S. Toueg, [The correctness proof of Ben-Or’s randomized consensus algorithm](https://drive.google.com/file/d/1a8bmpcSlI8JqA0xb0_oPJBFh0JCA3Z0g/view), *Distributed Computing* 25 (2012) (published version, linked from the first author's homepage), §§2 and 4 (setting and protocol), §5.2, Corollary 4 and its proof.
