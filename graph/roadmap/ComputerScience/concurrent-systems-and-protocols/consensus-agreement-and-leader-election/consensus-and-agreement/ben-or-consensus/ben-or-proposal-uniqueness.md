# Uniqueness of the proposed bit in a Ben-Or round

In any execution of Ben-Or's randomized consensus protocol with $n \ge 2$ processes and crash bound $0 \le f < n/2$, fix a round $k \ge 1$. Among the proposals in that round, at most one distinct bit occurs. This excludes $?$ from the count and does not require anyone to propose a bit.

## Depends on

- [Strong adversary for Ben-Or's consensus protocol](ben-or-strong-adversary.md)
- [Ben-Or's randomized consensus protocol](ben-or-protocol.md)

## Proof depends on

- [Majority quorums intersect](../../paxos-consensus/majority-intersect.md)

## Sources

- M. K. Aguilera and S. Toueg, [The correctness proof of Ben-Or’s randomized consensus algorithm](https://drive.google.com/file/d/1a8bmpcSlI8JqA0xb0_oPJBFh0JCA3Z0g/view), *Distributed Computing* 25 (2012) (published version, linked from the first author's homepage), §§2 and 4 (executions and proposals), §5.1, Lemma 1 and its proof (intersection of the two sets of senders supporting opposite bits, each with more than $n/2$ reports).
