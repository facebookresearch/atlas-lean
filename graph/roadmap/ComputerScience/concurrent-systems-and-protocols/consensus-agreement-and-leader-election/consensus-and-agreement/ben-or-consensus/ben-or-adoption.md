# Adoption from a proposal in a Ben-Or round

In Ben-Or's protocol with $n \ge 2$ processes and crash bound $0 \le f < n/2$, fix a round $k \ge 1$ and a bit $v$. Adoption from a proposal means setting the next estimate from a received bit proposal rather than a coin toss.

- If a process adopts $v$ from a proposal in round $k$, then $v$ has a round $k$ majority at some time.
- If $v$ has a round $k$ majority at any time, then every adoption from a proposal in round $k$ is of $v$.

## Depends on

- [Strong adversary for Ben-Or's consensus protocol](ben-or-strong-adversary.md)
- [Ben-Or's randomized consensus protocol](ben-or-protocol.md)
- [Round majorities in Ben-Or's protocol](ben-or-round-majority.md)

## Proof depends on

- [Majority quorums intersect](../../paxos-consensus/majority-intersect.md)

## Sources

- M. K. Aguilera and S. Toueg, [The correctness proof of Ben-Or’s randomized consensus algorithm](https://drive.google.com/file/d/1a8bmpcSlI8JqA0xb0_oPJBFh0JCA3Z0g/view), *Distributed Computing* 25 (2012) (published version, linked from the first author's homepage), §§2 and 4 (setting and protocol), §5.2, definition of D-get and Lemma 5, parts (1) and (2), with the majority observation before the lemma.
