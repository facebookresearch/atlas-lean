# A Ben-Or decision locks the next round

In Ben-Or's protocol with $n \ge 2$ processes and crash bound $0 \le f < n/2$, suppose any process decides a bit $v$ in round $k \ge 1$. Then $v$ is locked for round $k+1$.

## Depends on

- [Strong adversary for Ben-Or's consensus protocol](ben-or-strong-adversary.md)
- [Ben-Or's randomized consensus protocol](ben-or-protocol.md)
- [Locked rounds in Ben-Or's protocol](ben-or-locked-round.md)

## Proof depends on

- [Uniqueness of the proposed bit in a Ben-Or round](ben-or-proposal-uniqueness.md)

## Sources

- M. K. Aguilera and S. Toueg, [The correctness proof of Ben-Or’s randomized consensus algorithm](https://drive.google.com/file/d/1a8bmpcSlI8JqA0xb0_oPJBFh0JCA3Z0g/view), *Distributed Computing* 25 (2012) (published version, linked from the first author's homepage), §§2 and 4 (setting and protocol), §5.1, Lemma 2 and its proof (intersection of any $f+1$ senders proposing $v$ to the decider with the $n-f$ proposal senders seen by a process entering the next round).
