# Locked rounds in Ben-Or's protocol

In Ben-Or's protocol with $n \ge 2$ processes and crash bound $0 \le f < n/2$, a process starts round $k \ge 1$ upon completing $k-1$ iterations of the protocol, with the input as its estimate for round $1$. A bit $v$ is *locked for round $k$* if every process that starts that round enters it with estimate $v$. This concerns each process at its own entry time, including processes that crash later.

## Depends on

- [Strong adversary for Ben-Or's consensus protocol](ben-or-strong-adversary.md)
- [Ben-Or's randomized consensus protocol](ben-or-protocol.md)

## Sources

- M. K. Aguilera and S. Toueg, [The correctness proof of Ben-Or’s randomized consensus algorithm](https://drive.google.com/file/d/1a8bmpcSlI8JqA0xb0_oPJBFh0JCA3Z0g/view), *Distributed Computing* 25 (2012) (published version, linked from the first author's homepage), §§2 and 4 (setting and protocol), §5, definitions before §5.1, and §5.2, footnote 4.
